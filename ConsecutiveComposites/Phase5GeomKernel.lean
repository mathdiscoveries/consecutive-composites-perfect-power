module

/-!
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes

# Zero-Mathlib Pure-Kernel `GeomCert` Verifier (`Phase5GeomKernel.lean`)

Pure `Init`-only (zero Mathlib import!) structural refutation-tree verifier for `CubeGeomVecFeasible`
on `24 ≤ k ≤ 54`, using MRV prime ordering + `N = 1` wildcard collapse + reverse symmetry.
Soundness against `CubeGeomVecFeasible` is proved in `Phase5CubeGeomDischarge.lean`.
-/

@[expose] public section

namespace ConsecutiveComposites

/-- Explicit refutation certificate tree for `CubeGeomVecFeasible k r`. -/
inductive GeomCert where
  /-- Dead leaf: pruning rule `rule ∈ {1, 2, 3, 4}` fails at split `m1 ≤ 5`. -/
  | d (m1 rule : Nat)
  /-- Full branch on the next prime `p` (`r = 0..p-1`, modulo reverse symmetry when `symTied`). -/
  | b (kids : List GeomCert)
  /-- Wildcard branch for `p^2 ≥ k`, `2p > k`, `d ≥ 5`: explicit `r = 0..k-p-1` + 1 wildcard `r ∈ [k-p, p)`. -/
  | w (kids : List GeomCert) (wild : GeomCert)

/-- Assigned prime residue entry `(index_in_ps, prime_p, residue_r)`. -/
structure GeomAss where
  idx : Nat
  p : Nat
  r : Nat

/-- Precomputed per-prime suffix bounds in MRV prime order. -/
structure GeomPEntry where
  p : Nat
  sufG : Nat
  sufN : Nat
  sufPlus : Nat

def geomRevRes (k p r : Nat) : Nat := (k - 1 + p - r % p) % p

def geomNVal (k p r : Nat) : Nat := if Nat.blt r k then (k - 1 - r) / p + 1 else 0

def geomNpVal (k p r : Nat) : Nat :=
  let N := geomNVal k p r
  if Nat.ble k (p * p) && N % 3 == 1 then N - 1 else N

def geomGainVal (k p r : Nat) : Nat :=
  let Np := geomNpVal k p r
  if Np == 0 then 0 else Np + 1

def geomBmVal : Nat → Nat
  | 0 => 1 | 1 => 4 | 2 => 13 | 3 => 40 | 4 => 121 | _ => 364

def geomQcapVal : Nat → Nat
  | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 6 | 4 => 12 | _ => 21

def geomAnyHitAll (i : Nat) : List GeomAss → Bool
  | [] => false
  | a :: rest => if i % a.p == a.r then true else geomAnyHitAll i rest

def geomAnyHitLt (m1 i : Nat) : List GeomAss → Bool
  | [] => false
  | a :: rest => if Nat.blt a.idx m1 && (i % a.p == a.r) then true else geomAnyHitLt m1 i rest

def geomAnyHitGe (m1 i : Nat) : List GeomAss → Bool
  | [] => false
  | a :: rest => if Nat.ble m1 a.idx && (i % a.p == a.r) then true else geomAnyHitGe m1 i rest

def geomCountHits2Ge (m1 i : Nat) : List GeomAss → Nat → Nat
  | [], acc => acc
  | a :: rest, acc =>
    if Nat.ble m1 a.idx && (i % a.p == a.r) then
      if acc == 1 then 2 else geomCountHits2Ge m1 i rest 1
    else geomCountHits2Ge m1 i rest acc

def geomCountUnow (ass : List GeomAss) : Nat → Nat → Nat
  | 0, acc => acc
  | i + 1, acc =>
    if geomAnyHitAll (i + 1) ass then geomCountUnow ass i acc
    else geomCountUnow ass i (acc + 1)

def geomCountNu (m1 : Nat) (ass : List GeomAss) : Nat → Nat → Nat
  | 0, acc => acc
  | i + 1, acc =>
    if geomAnyHitLt m1 i ass && !geomAnyHitGe m1 i ass then geomCountNu m1 ass i (acc + 1)
    else geomCountNu m1 ass i acc

def geomCountNuQ1 (m1 : Nat) (ass : List GeomAss) : Nat → Nat → Nat → Nat × Nat
  | 0, nu, q1 => (nu, q1)
  | i + 1, nu, q1 =>
    match geomCountHits2Ge m1 i ass 0 with
    | 0 => if geomAnyHitLt m1 i ass then geomCountNuQ1 m1 ass i (nu + 1) q1 else geomCountNuQ1 m1 ass i nu q1
    | 1 => geomCountNuQ1 m1 ass i nu (q1 + 1)
    | _ => geomCountNuQ1 m1 ass i nu q1

def geomSumG (k m1 : Nat) : List GeomAss → Nat → Nat
  | [], acc => acc
  | a :: rest, acc =>
    if Nat.ble m1 a.idx then geomSumG k m1 rest (acc + geomGainVal k a.p a.r)
    else geomSumG k m1 rest acc

def geomSumNplus (k m1 : Nat) : List GeomAss → Nat → Nat
  | [], acc => acc
  | a :: rest, acc =>
    if Nat.ble m1 a.idx && Nat.ble 1 (geomNpVal k a.p a.r) then geomSumNplus k m1 rest (acc + 1)
    else geomSumNplus k m1 rest acc

def geomMaxGain (k p : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | r + 1, acc =>
    let g := geomGainVal k p r
    geomMaxGain k p r (if Nat.blt acc g then g else acc)

def geomHasPlus (k p : Nat) : Nat → Bool
  | 0 => false
  | r + 1 => if Nat.ble 1 (geomNpVal k p r) then true else geomHasPlus k p r

def geomBuildPEntries (k : Nat) : List Nat → List GeomPEntry × Nat × Nat × Nat
  | [] => ([], 0, 0, 0)
  | p :: ps =>
    match geomBuildPEntries k ps with
    | (es, sg, sn, sp) =>
      let mg := geomMaxGain k p p 0
      let mn := (k - 1) / p + 1
      let mp := if geomHasPlus k p p then 1 else 0
      (⟨p, sg, sn, sp⟩ :: es, sg + mg, sn + mn, sp + mp)

def geomGetSufGAt (es : List GeomPEntry) (totG : Nat) : Nat → Nat
  | 0 => totG
  | idx + 1 => match es[idx]? with | some e => e.sufG | none => 0

def geomCheckLeaf (k : Nat) (allEs : List GeomPEntry) (totG : Nat)
    (d sufGd sufNd sufPd : Nat) (ass : List GeomAss) (wildN : Nat)
    (m1 rule : Nat) : Bool :=
  if Nat.blt 5 m1 then false
  else
    let sg := if Nat.ble m1 d then sufGd else geomGetSufGAt allEs totG m1
    let bm := geomBmVal m1
    let remN := sufNd + wildN
    if rule == 1 then
      let Unow := geomCountUnow ass (k - 2) 0
      let G := geomSumG k m1 ass 0
      Nat.blt (2 * Unow + G + sg + bm + 1) (2 * k)
    else if Nat.blt d m1 then false
    else if rule == 2 then
      let nu := geomCountNu m1 ass k 0
      Nat.blt (remN + geomQcapVal m1) nu
    else if rule == 3 then
      let Unow := geomCountUnow ass (k - 2) 0
      let G := geomSumG k m1 ass 0
      let nu := geomCountNu m1 ass k 0
      let q0 := nu - remN
      let rhs := 2 * Unow + G + sg + bm
      if Nat.ble q0 1 then Nat.blt (rhs + 1) (2 * k)
      else Nat.blt (rhs + 2 * q0) (2 * k + q0 * q0)
    else if rule == 4 then
      match geomCountNuQ1 m1 ass k 0 0 with
      | (nu, q1) =>
        let cnu := if Nat.blt 1 nu then (if Nat.ble (nu - 1) remN then nu - 1 else remN) else 0
        let nua := nu - cnu
        let np := geomSumNplus k m1 ass 0
        Nat.blt (np + sufPd + bm + remN) (q1 + 2 * cnu + nua * nua)
    else false

def geomCheckKids (k p : Nat) (symTied : Bool) (fn : Nat → Bool → GeomCert → Bool) :
    Nat → Nat → List GeomCert → Bool
  | 0, _, kids => kids.isEmpty
  | steps + 1, r, kids =>
    let rev := geomRevRes k p r
    if symTied && Nat.blt rev r then
      geomCheckKids k p symTied fn steps (r + 1) kids
    else
      match kids with
      | [] => false
      | c :: cs =>
        if fn r (symTied && (r == rev)) c then
          geomCheckKids k p symTied fn steps (r + 1) cs
        else false

/-- Pure structural recursion on `rem : List GeomPEntry` (zero `WellFounded.fix`!). -/
def geomCheckCert (k : Nat) (allEs : List GeomPEntry) (totG : Nat) :
    List GeomPEntry → Nat → Nat → Nat → Nat → List GeomAss → Nat → Bool → GeomCert → Bool
  | [], d, sufGd, sufNd, sufPd, ass, wildN, _, cert =>
    match cert with
    | .d m1 rule => geomCheckLeaf k allEs totG d sufGd sufNd sufPd ass wildN m1 rule
    | _ => false
  | ent :: rest, d, sufGd, sufNd, sufPd, ass, wildN, symTied, cert =>
    match cert with
    | .d m1 rule => geomCheckLeaf k allEs totG d sufGd sufNd sufPd ass wildN m1 rule
    | .b kids =>
      geomCheckKids k ent.p symTied
        (fun r nextTied c =>
          geomCheckCert k allEs totG rest (d + 1) ent.sufG ent.sufN ent.sufPlus
            (⟨d, ent.p, r⟩ :: ass) wildN nextTied c)
        ent.p 0 kids
    | .w kids wild =>
      let p := ent.p
      if Nat.ble k (p * p) && Nat.blt k (2 * p) && Nat.ble 5 d then
        if geomCheckKids k p symTied
          (fun r nextTied c =>
            geomCheckCert k allEs totG rest (d + 1) ent.sufG ent.sufN ent.sufPlus
              (⟨d, p, r⟩ :: ass) wildN nextTied c)
          (k - p) 0 kids then
          geomCheckCert k allEs totG rest (d + 1) ent.sufG ent.sufN ent.sufPlus
            ass (wildN + 1) false wild
        else false
      else false

def geomIsPrimeSmall (n : Nat) : Bool :=
  Nat.ble 2 n && (List.range n).all (fun d => Nat.blt d 2 || Nat.blt n (d * d) || n % d != 0)

def geomInsMrv (k x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys =>
    let bx := if Nat.ble k (x * x) && Nat.blt k (2 * x) then k - x + 1 else x
    let by_ := if Nat.ble k (y * y) && Nat.blt k (2 * y) then k - y + 1 else y
    if Nat.blt bx by_ || (bx == by_ && Nat.ble x y) then x :: y :: ys else y :: geomInsMrv k x ys

def geomSortMrv (k : Nat) : List Nat → List Nat
  | [] => []
  | p :: ps => geomInsMrv k p (geomSortMrv k ps)

def geomMrvPrimes (k : Nat) : List Nat :=
  let ps := (List.range k).filter geomIsPrimeSmall
  ps.take 5 ++ geomSortMrv k (ps.drop 5)

def geomVerifyK (k : Nat) (c : GeomCert) : Bool :=
  let ps := geomMrvPrimes k
  match geomBuildPEntries k ps with
  | (es, totG, totN, totP) =>
    geomCheckCert k es totG es 0 totG totN totP [] 0 true c

end ConsecutiveComposites
