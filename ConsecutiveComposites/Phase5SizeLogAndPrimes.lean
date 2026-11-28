module

public import ConsecutiveComposites.Phase5LogAndSizeSound

/-!
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes

# Phase-5 Pure-Kernel Log Tables & Pass-A Prime/Factorial Checkpoints (`Phase5SizeLogAndPrimes.lean`)

100% pure-kernel Lean 4 (`0 sorry`, `0 native_decide`, standard 3 axioms only):
- Depth-10 `NatTree` certified log tables (`mloTree`, `mhiTree`, `lloFast`, `lhiFast`).
- Balanced key-value tree `KvTree`.
- Pass-A 19 prime/factorial chunks (`1..18,500`) and `primeCkTree_sound`.
-/

@[expose] public section

namespace ConsecutiveComposites

/-! ## 1. Depth-10 `NatTree` Log Bounds (`mloTree`, `mhiTree`) -/

def mloSub_0 : NatTree :=
  (.node (.node (.node (.node (.node (.node (.leaf 465163190) (.leaf 465228686)) (.node (.leaf 465294118) (.leaf 465359486))) (.node (.node (.leaf 465424790) (.leaf 465490030)) (.node (.leaf 465555206) (.leaf 465620318)))) (.node (.node (.node (.leaf 465685366) (.leaf 465750354)) (.node (.leaf 465815278) (.leaf 465880138))) (.node (.node (.leaf 465944937) (.leaf 466009673)) (.node (.leaf 466074346) (.leaf 466138958))))) (.node (.node (.node (.node (.leaf 466203506) (.leaf 466267994)) (.node (.leaf 466332418) (.leaf 466396782))) (.node (.node (.leaf 466461083) (.leaf 466525323)) (.node (.leaf 466589502) (.leaf 466653619)))) (.node (.node (.node (.leaf 466717675) (.leaf 466781670)) (.node (.leaf 466845604) (.leaf 466909477))) (.node (.node (.leaf 466973289) (.leaf 467037041)) (.node (.leaf 467100732) (.leaf 467164363)))))) (.node (.node (.node (.node (.node (.leaf 467227934) (.leaf 467291444)) (.node (.leaf 467354894) (.leaf 467418284))) (.node (.node (.leaf 467481615) (.leaf 467544886)) (.node (.leaf 467608097) (.leaf 467671249)))) (.node (.node (.node (.leaf 467734342) (.leaf 467797375)) (.node (.leaf 467860349) (.leaf 467923264))) (.node (.node (.leaf 467986121) (.leaf 468048918)) (.node (.leaf 468111656) (.leaf 468174336))))) (.node (.node (.node (.node (.leaf 468236958) (.leaf 468299521)) (.node (.leaf 468362026) (.leaf 468424472))) (.node (.node (.leaf 468486861) (.leaf 468549191)) (.node (.leaf 468611464) (.leaf 468673679)))) (.node (.node (.node (.leaf 468735837) (.leaf 468797937)) (.node (.leaf 468859979) (.leaf 468921965))) (.node (.node (.leaf 468983893) (.leaf 469045764)) (.node (.leaf 469107578) (.leaf 469169335)))))))

def mloSub_1 : NatTree :=
  (.node (.node (.node (.node (.node (.node (.leaf 469231035) (.leaf 469292679)) (.node (.leaf 469354266) (.leaf 469415796))) (.node (.node (.leaf 469477270) (.leaf 469538688)) (.node (.leaf 469600050) (.leaf 469661356)))) (.node (.node (.node (.leaf 469722606) (.leaf 469783800)) (.node (.leaf 469844938) (.leaf 469906020))) (.node (.node (.leaf 469967047) (.leaf 470028019)) (.node (.leaf 470088935) (.leaf 470149795))))) (.node (.node (.node (.node (.leaf 470210601) (.leaf 470271352)) (.node (.leaf 470332048) (.leaf 470392688))) (.node (.node (.leaf 470453274) (.leaf 470513806)) (.node (.leaf 470574283) (.leaf 470634706)))) (.node (.node (.node (.leaf 470695074) (.leaf 470755388)) (.node (.leaf 470815648) (.leaf 470875853))) (.node (.node (.leaf 470936005) (.leaf 470996102)) (.node (.leaf 471056146) (.leaf 471116137)))))) (.node (.node (.node (.node (.node (.leaf 471176074) (.leaf 471235957)) (.node (.leaf 471295786) (.leaf 471355562))) (.node (.node (.leaf 471415285) (.leaf 471474956)) (.node (.leaf 471534573) (.leaf 471594137)))) (.node (.node (.node (.leaf 471653649) (.leaf 471713108)) (.node (.leaf 471772514) (.leaf 471831867))) (.node (.node (.leaf 471891168) (.leaf 471950417)) (.node (.leaf 472009613) (.leaf 472068757))))) (.node (.node (.node (.node (.leaf 472127849) (.leaf 472186889)) (.node (.leaf 472245877) (.leaf 472304814))) (.node (.node (.leaf 472363699) (.leaf 472422532)) (.node (.leaf 472481314) (.leaf 472540044)))) (.node (.node (.node (.leaf 472598723) (.leaf 472657350)) (.node (.leaf 472715926) (.leaf 472774452))) (.node (.node (.leaf 472832926) (.leaf 472891349)) (.node (.leaf 472949722) (.leaf 473008044)))))))

def mloSub_2 : NatTree :=
  (.node (.node (.node (.node (.node (.node (.leaf 473066315) (.leaf 473124536)) (.node (.leaf 473182706) (.leaf 473240826))) (.node (.node (.leaf 473298896) (.leaf 473356915)) (.node (.leaf 473414885) (.leaf 473472803)))) (.node (.node (.node (.leaf 473530673) (.leaf 473588492)) (.node (.leaf 473646262) (.leaf 473703982))) (.node (.node (.leaf 473761652) (.leaf 473819274)) (.node (.leaf 473876844) (.leaf 473934366))))) (.node (.node (.node (.node (.leaf 473991840) (.leaf 474049262)) (.node (.leaf 474106636) (.leaf 474163962))) (.node (.node (.leaf 474221240) (.leaf 474278466)) (.node (.leaf 474335644) (.leaf 474392774)))) (.node (.node (.node (.leaf 474449856) (.leaf 474506890)) (.node (.leaf 474563876) (.leaf 474620814))) (.node (.node (.leaf 474677702) (.leaf 474734540)) (.node (.leaf 474791330) (.leaf 474848072)))))) (.node (.node (.node (.node (.node (.leaf 474904766) (.leaf 474961412)) (.node (.leaf 475018014) (.leaf 475074568))) (.node (.node (.leaf 475131074) (.leaf 475187532)) (.node (.leaf 475243942) (.leaf 475300304)))) (.node (.node (.node (.leaf 475356618) (.leaf 475412885)) (.node (.leaf 475469107) (.leaf 475525281))) (.node (.node (.leaf 475581407) (.leaf 475637486)) (.node (.leaf 475693520) (.leaf 475749506))))) (.node (.node (.node (.node (.leaf 475805445) (.leaf 475861339)) (.node (.leaf 475917185) (.leaf 475972985))) (.node (.node (.leaf 476028739) (.leaf 476084446)) (.node (.leaf 476140108) (.leaf 476195722)))) (.node (.node (.node (.leaf 476251292) (.leaf 476306814)) (.node (.leaf 476362292) (.leaf 476417723))) (.node (.node (.leaf 476473109) (.leaf 476528449)) (.node (.leaf 476583743) (.leaf 476638992)))))))

def mloSub_3 : NatTree :=
  (.node (.node (.node (.node (.node (.node (.leaf 476694195) (.leaf 476749353)) (.node (.leaf 476804466) (.leaf 476859533))) (.node (.node (.leaf 476914555) (.leaf 476969532)) (.node (.leaf 477024464) (.leaf 477079351)))) (.node (.node (.node (.leaf 477134193) (.leaf 477188991)) (.node (.leaf 477243744) (.leaf 477298452))) (.node (.node (.leaf 477353116) (.leaf 477407735)) (.node (.leaf 477462310) (.leaf 477516840))))) (.node (.node (.node (.node (.leaf 477571326) (.leaf 477625768)) (.node (.leaf 477680166) (.leaf 477734520))) (.node (.node (.leaf 477788830) (.leaf 477843096)) (.node (.leaf 477897318) (.leaf 477951496)))) (.node (.node (.node (.leaf 478005631) (.leaf 478059722)) (.node (.leaf 478113769) (.leaf 478167773))) (.node (.node (.leaf 478221733) (.leaf 478275650)) (.node (.leaf 478329523) (.leaf 478383354)))))) (.node (.node (.node (.node (.node (.leaf 478437141) (.leaf 478490885)) (.node (.leaf 478544586) (.leaf 478598245))) (.node (.node (.leaf 478651861) (.leaf 478705433)) (.node (.leaf 478758962) (.leaf 478812449)))) (.node (.node (.node (.leaf 478865893) (.leaf 478919295)) (.node (.leaf 478972655) (.leaf 479025972))) (.node (.node (.leaf 479079247) (.leaf 479132479)) (.node (.leaf 479185670) (.leaf 479238818))))) (.node (.node (.node (.node (.leaf 479291924) (.leaf 479344988)) (.node (.leaf 479398011) (.leaf 479450991))) (.node (.node (.leaf 479503930) (.leaf 479556827)) (.node (.leaf 479609683) (.leaf 479662497)))) (.node (.node (.node (.leaf 479715269) (.leaf 479768000)) (.node (.leaf 479820689) (.leaf 479873337))) (.node (.node (.leaf 479925944) (.leaf 479978509)) (.node (.leaf 480031033) (.leaf 480083517)))))))

def mloSub_4 : NatTree :=
  (.node (.node (.node (.node (.node (.node (.leaf 480135959) (.leaf 480188360)) (.node (.leaf 480240720) (.leaf 480293040))) (.node (.node (.leaf 480345319) (.leaf 480397557)) (.node (.leaf 480449755) (.leaf 480501911)))) (.node (.node (.node (.leaf 480554027) (.leaf 480606103)) (.node (.leaf 480658139) (.leaf 480710135))) (.node (.node (.leaf 480762090) (.leaf 480814004)) (.node (.leaf 480865878) (.leaf 480917712))))) (.node (.node (.node (.node (.leaf 480969506) (.leaf 481021260)) (.node (.leaf 481072974) (.leaf 481124648))) (.node (.node (.leaf 481176284) (.leaf 481227880)) (.node (.leaf 481279436) (.leaf 481330952)))) (.node (.node (.node (.leaf 481382428) (.leaf 481433866)) (.node (.leaf 481485264) (.leaf 481536622))) (.node (.node (.leaf 481587941) (.leaf 481639221)) (.node (.leaf 481690462) (.leaf 481741664)))))) (.node (.node (.node (.node (.node (.leaf 481792826) (.leaf 481843950)) (.node (.leaf 481895035) (.leaf 481946081))) (.node (.node (.leaf 481997088) (.leaf 482048056)) (.node (.leaf 482098986) (.leaf 482149877)))) (.node (.node (.node (.leaf 482200730) (.leaf 482251544)) (.node (.leaf 482302319) (.leaf 482353056))) (.node (.node (.leaf 482403755) (.leaf 482454416)) (.node (.leaf 482505038) (.leaf 482555622))))) (.node (.node (.node (.node (.leaf 482606168) (.leaf 482656676)) (.node (.leaf 482707146) (.leaf 482757578))) (.node (.node (.leaf 482807972) (.leaf 482858329)) (.node (.leaf 482908647) (.leaf 482958928)))) (.node (.node (.node (.leaf 483009171) (.leaf 483059377)) (.node (.leaf 483109546) (.leaf 483159677))) (.node (.node (.leaf 483209770) (.leaf 483259825)) (.node (.leaf 483309843) (.leaf 483359824)))))))

def mloSub_5 : NatTree :=
  (.node (.node (.node (.node (.node (.node (.leaf 483409769) (.leaf 483459676)) (.node (.leaf 483509546) (.leaf 483559379))) (.node (.node (.leaf 483609175) (.leaf 483658934)) (.node (.leaf 483708656) (.leaf 483758341)))) (.node (.node (.node (.leaf 483807990) (.leaf 483857602)) (.node (.leaf 483907177) (.leaf 483956715))) (.node (.node (.leaf 484006217) (.leaf 484055683)) (.node (.leaf 484105112) (.leaf 484154505))))) (.node (.node (.node (.node (.leaf 484203861) (.leaf 484253181)) (.node (.leaf 484302465) (.leaf 484351713))) (.node (.node (.leaf 484400925) (.leaf 484450101)) (.node (.leaf 484499241) (.leaf 484548345)))) (.node (.node (.node (.leaf 484597413) (.leaf 484646445)) (.node (.leaf 484695441) (.leaf 484744401))) (.node (.node (.leaf 484793325) (.leaf 484842214)) (.node (.leaf 484891067) (.leaf 484939885)))))) (.node (.node (.node (.node (.node (.leaf 484988667) (.leaf 485037414)) (.node (.leaf 485086126) (.leaf 485134802))) (.node (.node (.leaf 485183443) (.leaf 485232048)) (.node (.leaf 485280619) (.leaf 485329155)))) (.node (.node (.node (.leaf 485377655) (.leaf 485426120)) (.node (.leaf 485474550) (.leaf 485522946))) (.node (.node (.leaf 485571306) (.leaf 485619631)) (.node (.leaf 485667922) (.leaf 485716178))))) (.node (.node (.node (.node (.leaf 485764399) (.leaf 485812586)) (.node (.leaf 485860738) (.leaf 485908855))) (.node (.node (.leaf 485956939) (.leaf 486004987)) (.node (.leaf 486053002) (.leaf 486100982)))) (.node (.node (.node (.leaf 486148928) (.leaf 486196840)) (.node (.leaf 486244717) (.leaf 486292561))) (.node (.node (.leaf 486340369) (.leaf 486388145)) (.node (.leaf 486435885) (.leaf 486483593)))))))

def mloSub_6 : NatTree :=
  (.node (.node (.node (.node (.node (.node (.leaf 486531265) (.leaf 486578905)) (.node (.leaf 486626510) (.leaf 486674082))) (.node (.node (.leaf 486721620) (.leaf 486769124)) (.node (.leaf 486816596) (.leaf 486864032)))) (.node (.node (.node (.leaf 486911436) (.leaf 486958807)) (.node (.leaf 487006143) (.leaf 487053447))) (.node (.node (.leaf 487100718) (.leaf 487147954)) (.node (.leaf 487195158) (.leaf 487242330))))) (.node (.node (.node (.node (.leaf 487289466) (.leaf 487336570)) (.node (.leaf 487383642) (.leaf 487430681))) (.node (.node (.leaf 487477685) (.leaf 487524657)) (.node (.leaf 487571597) (.leaf 487618505)))) (.node (.node (.node (.leaf 487665379) (.leaf 487712219)) (.node (.leaf 487759027) (.leaf 487805803))) (.node (.node (.leaf 487852547) (.leaf 487899259)) (.node (.leaf 487945939) (.leaf 487992584)))))) (.node (.node (.node (.node (.node (.leaf 488039196) (.leaf 488085776)) (.node (.leaf 488132324) (.leaf 488178840))) (.node (.node (.leaf 488225324) (.leaf 488271776)) (.node (.leaf 488318196) (.leaf 488364584)))) (.node (.node (.node (.leaf 488410940) (.leaf 488457264)) (.node (.leaf 488503556) (.leaf 488549816))) (.node (.node (.leaf 488596044) (.leaf 488642240)) (.node (.leaf 488688404) (.leaf 488734536))))) (.node (.node (.node (.node (.leaf 488780636) (.leaf 488826704)) (.node (.leaf 488872741) (.leaf 488918749))) (.node (.node (.leaf 488964725) (.leaf 489010669)) (.node (.leaf 489056581) (.leaf 489102461)))) (.node (.node (.node (.leaf 489148309) (.leaf 489194126)) (.node (.leaf 489239914) (.leaf 489285670))) (.node (.node (.leaf 489331394) (.leaf 489377086)) (.node (.leaf 489422748) (.leaf 489468380)))))))

def mloSub_7 : NatTree :=
  (.node (.node (.node (.node (.node (.node (.leaf 489513980) (.leaf 489559548)) (.node (.leaf 489605086) (.leaf 489650594))) (.node (.node (.leaf 489696070) (.leaf 489741514)) (.node (.leaf 489786930) (.leaf 489832314)))) (.node (.node (.node (.leaf 489877666) (.leaf 489922990)) (.node (.leaf 489968282) (.leaf 490013543))) (.node (.node (.leaf 490058775) (.leaf 490103975)) (.node (.leaf 490149145) (.leaf 490194285))))) (.node (.node (.node (.node (.leaf 490239394) (.leaf 490284474)) (.node (.leaf 490329522) (.leaf 490374541))) (.node (.node (.leaf 490419529) (.leaf 490464488)) (.node (.leaf 490509416) (.leaf 490554314)))) (.node (.node (.node (.leaf 490599182) (.leaf 490644020)) (.node (.leaf 490688828) (.leaf 490733607))) (.node (.node (.leaf 490778355) (.leaf 490823074)) (.node (.leaf 490867762) (.leaf 490912422)))))) (.node (.node (.node (.node (.node (.leaf 490957051) (.leaf 491001651)) (.node (.leaf 491046221) (.leaf 491090761))) (.node (.node (.leaf 491135273) (.leaf 491179754)) (.node (.leaf 491224206) (.leaf 491268629)))) (.node (.node (.node (.leaf 491313022) (.leaf 491357386)) (.node (.leaf 491401721) (.leaf 491446026))) (.node (.node (.leaf 491490302) (.leaf 491534549)) (.node (.leaf 491578767) (.leaf 491622955))))) (.node (.node (.node (.node (.leaf 491667115) (.leaf 491711246)) (.node (.leaf 491755347) (.leaf 491799419))) (.node (.node (.leaf 491843463) (.leaf 491887478)) (.node (.leaf 491931464) (.leaf 491975421)))) (.node (.node (.node (.leaf 492019349) (.leaf 492063249)) (.node (.leaf 492107120) (.leaf 492150962))) (.node (.node (.leaf 492194775) (.leaf 492238560)) (.node (.leaf 492282316) (.leaf 492326044)))))))

def mloSub_8 : NatTree :=
  (.node (.node (.node (.node (.node (.node (.leaf 492369744) (.leaf 492413415)) (.node (.leaf 492457058) (.leaf 492500672))) (.node (.node (.leaf 492544258) (.leaf 492587815)) (.node (.leaf 492631344) (.leaf 492674845)))) (.node (.node (.node (.leaf 492718318) (.leaf 492761763)) (.node (.leaf 492805180) (.leaf 492848569))) (.node (.node (.leaf 492891929) (.leaf 492935261)) (.node (.leaf 492978566) (.leaf 493021843))))) (.node (.node (.node (.node (.leaf 493065092) (.leaf 493108313)) (.node (.leaf 493151506) (.leaf 493194671))) (.node (.node (.leaf 493237809) (.leaf 493280919)) (.node (.leaf 493324001) (.leaf 493367055)))) (.node (.node (.node (.leaf 493410082) (.leaf 493453081)) (.node (.leaf 493496053) (.leaf 493538997))) (.node (.node (.leaf 493581914) (.leaf 493624803)) (.node (.leaf 493667665) (.leaf 493710500)))))) (.node (.node (.node (.node (.node (.leaf 493753307) (.leaf 493796087)) (.node (.leaf 493838840) (.leaf 493881566))) (.node (.node (.leaf 493924264) (.leaf 493966935)) (.node (.leaf 494009579) (.leaf 494052196)))) (.node (.node (.node (.leaf 494094786) (.leaf 494137349)) (.node (.leaf 494179885) (.leaf 494222394))) (.node (.node (.leaf 494264876) (.leaf 494307331)) (.node (.leaf 494349760) (.leaf 494392162))))) (.node (.node (.node (.node (.leaf 494434537) (.leaf 494476885)) (.node (.leaf 494519206) (.leaf 494561500))) (.node (.node (.leaf 494603767) (.leaf 494646009)) (.node (.leaf 494688224) (.leaf 494730413)))) (.node (.node (.node (.leaf 494772575) (.leaf 494814710)) (.node (.leaf 494856819) (.leaf 494898901))) (.node (.node (.leaf 494940957) (.leaf 494982987)) (.node (.leaf 495024990) (.leaf 495066967)))))))

def mloSub_9 : NatTree :=
  (.node (.node (.node (.node (.node (.node (.leaf 495108918) (.leaf 495150843)) (.node (.leaf 495192741) (.leaf 495234614))) (.node (.node (.leaf 495276460) (.leaf 495318280)) (.node (.leaf 495360074) (.leaf 495401842)))) (.node (.node (.node (.leaf 495443584) (.leaf 495485300)) (.node (.leaf 495526990) (.leaf 495568655))) (.node (.node (.leaf 495610293) (.leaf 495651906)) (.node (.leaf 495693493) (.leaf 495735054))))) (.node (.node (.node (.node (.leaf 495776589) (.leaf 495818099)) (.node (.leaf 495859583) (.leaf 495901041))) (.node (.node (.leaf 495942474) (.leaf 495983881)) (.node (.leaf 496025263) (.leaf 496066619)))) (.node (.node (.node (.leaf 496107949) (.leaf 496149255)) (.node (.leaf 496190535) (.leaf 496231789))) (.node (.node (.leaf 496273018) (.leaf 496314222)) (.node (.leaf 496355400) (.leaf 496396554)))))) (.node (.node (.node (.node (.node (.leaf 496437682) (.leaf 496478785)) (.node (.leaf 496519863) (.leaf 496560916))) (.node (.node (.leaf 496601944) (.leaf 496642946)) (.node (.leaf 496683924) (.leaf 496724876)))) (.node (.node (.node (.leaf 496765804) (.leaf 496806706)) (.node (.leaf 496847584) (.leaf 496888436))) (.node (.node (.leaf 496929264) (.leaf 496970067)) (.node (.leaf 497010845) (.leaf 497051599))))) (.node (.node (.node (.node (.leaf 497092327) (.leaf 497133031)) (.node (.leaf 497173711) (.leaf 497214365))) (.node (.node (.leaf 497254995) (.leaf 497295601)) (.node (.leaf 497336182) (.leaf 497376738)))) (.node (.node (.node (.leaf 497417270) (.leaf 497457778)) (.node (.leaf 497498261) (.leaf 497538719))) (.node (.node (.leaf 497579153) (.leaf 497619563)) (.node (.leaf 497659949) (.leaf 497700311)))))))

def mloSub_10 : NatTree :=
  (.node (.node (.node (.node (.node (.node (.leaf 497740648) (.leaf 497780960)) (.node (.leaf 497821248) (.leaf 497861512))) (.node (.node (.leaf 497901752) (.leaf 497941968)) (.node (.leaf 497982160) (.leaf 498022328)))) (.node (.node (.node (.leaf 498062472) (.leaf 498102592)) (.node (.leaf 498142688) (.leaf 498182760))) (.node (.node (.leaf 498222808) (.leaf 498262832)) (.node (.leaf 498302832) (.leaf 498342808))))) (.node (.node (.node (.node (.leaf 498382760) (.leaf 498422688)) (.node (.leaf 498462594) (.leaf 498502476))) (.node (.node (.leaf 498542334) (.leaf 498582168)) (.node (.leaf 498621978) (.leaf 498661765)))) (.node (.node (.node (.leaf 498701529) (.leaf 498741269)) (.node (.leaf 498780985) (.leaf 498820677))) (.node (.node (.leaf 498860347) (.leaf 498899993)) (.node (.leaf 498939615) (.leaf 498979214)))))) (.node (.node (.node (.node (.node (.leaf 499018790) (.leaf 499058342)) (.node (.leaf 499097871) (.leaf 499137377))) (.node (.node (.leaf 499176859) (.leaf 499216319)) (.node (.leaf 499255755) (.leaf 499295168)))) (.node (.node (.node (.leaf 499334558) (.leaf 499373925)) (.node (.leaf 499413269) (.leaf 499452589))) (.node (.node (.leaf 499491887) (.leaf 499531161)) (.node (.leaf 499570413) (.leaf 499609641))))) (.node (.node (.node (.node (.leaf 499648847) (.leaf 499688030)) (.node (.leaf 499727190) (.leaf 499766327))) (.node (.node (.leaf 499805441) (.leaf 499844533)) (.node (.leaf 499883601) (.leaf 499922647)))) (.node (.node (.node (.leaf 499961671) (.leaf 500000671)) (.node (.leaf 500039649) (.leaf 500078605))) (.node (.node (.leaf 500117537) (.leaf 500156447)) (.node (.leaf 500195335) (.leaf 500234200)))))))

def mloSub_11 : NatTree :=
  (.node (.node (.node (.node (.node (.node (.leaf 500273043) (.leaf 500311863)) (.node (.leaf 500350661) (.leaf 500389437))) (.node (.node (.leaf 500428190) (.leaf 500466921)) (.node (.leaf 500505629) (.leaf 500544315)))) (.node (.node (.node (.leaf 500582979) (.leaf 500621620)) (.node (.leaf 500660239) (.leaf 500698836))) (.node (.node (.leaf 500737411) (.leaf 500775963)) (.node (.leaf 500814494) (.leaf 500853002))))) (.node (.node (.node (.node (.leaf 500891488) (.leaf 500929952)) (.node (.leaf 500968394) (.leaf 501006814))) (.node (.node (.leaf 501045212) (.leaf 501083588)) (.node (.leaf 501121942) (.leaf 501160274)))) (.node (.node (.node (.leaf 501198585) (.leaf 501236873)) (.node (.leaf 501275140) (.leaf 501313385))) (.node (.node (.leaf 501351608) (.leaf 501389809)) (.node (.leaf 501427989) (.leaf 501466146)))))) (.node (.node (.node (.node (.node (.leaf 501504282) (.leaf 501542397)) (.node (.leaf 501580490) (.leaf 501618561))) (.node (.node (.leaf 501656610) (.leaf 501694638)) (.node (.leaf 501732645) (.leaf 501770630)))) (.node (.node (.node (.leaf 501808594) (.leaf 501846537)) (.node (.leaf 501884457) (.leaf 501922356))) (.node (.node (.leaf 501960233) (.leaf 501998089)) (.node (.leaf 502035924) (.leaf 502073737))))) (.node (.node (.node (.node (.leaf 502111529) (.leaf 502149300)) (.node (.leaf 502187050) (.leaf 502224779))) (.node (.node (.leaf 502262487) (.leaf 502300174)) (.node (.leaf 502337839) (.leaf 502375483)))) (.node (.node (.node (.leaf 502413106) (.leaf 502450708)) (.node (.leaf 502488289) (.leaf 502525849))) (.node (.node (.leaf 502563388) (.leaf 502600905)) (.node (.leaf 502638402) (.leaf 502675878)))))))

def mloSub_12 : NatTree :=
  (.node (.node (.node (.node (.node (.node (.leaf 502713333) (.leaf 502750767)) (.node (.leaf 502788180) (.leaf 502825572))) (.node (.node (.leaf 502862944) (.leaf 502900295)) (.node (.leaf 502937625) (.leaf 502974934)))) (.node (.node (.node (.leaf 503012222) (.leaf 503049490)) (.node (.leaf 503086737) (.leaf 503123964))) (.node (.node (.leaf 503161170) (.leaf 503198355)) (.node (.leaf 503235519) (.leaf 503272663))))) (.node (.node (.node (.node (.leaf 503309787) (.leaf 503346890)) (.node (.leaf 503383973) (.leaf 503421035))) (.node (.node (.leaf 503458076) (.leaf 503495097)) (.node (.leaf 503532098) (.leaf 503569078)))) (.node (.node (.node (.leaf 503606038) (.leaf 503642978)) (.node (.leaf 503679897) (.leaf 503716796))) (.node (.node (.leaf 503753675) (.leaf 503790533)) (.node (.leaf 503827371) (.leaf 503864189)))))) (.node (.node (.node (.node (.node (.leaf 503900987) (.leaf 503937764)) (.node (.leaf 503974521) (.leaf 504011258))) (.node (.node (.leaf 504047975) (.leaf 504084672)) (.node (.leaf 504121349) (.leaf 504158006)))) (.node (.node (.node (.leaf 504194643) (.leaf 504231260)) (.node (.leaf 504267857) (.leaf 504304434))) (.node (.node (.leaf 504340991) (.leaf 504377528)) (.node (.leaf 504414045) (.leaf 504450543))))) (.node (.node (.node (.node (.leaf 504487021) (.leaf 504523479)) (.node (.leaf 504559917) (.leaf 504596335))) (.node (.node (.leaf 504632733) (.leaf 504669112)) (.node (.leaf 504705471) (.leaf 504741810)))) (.node (.node (.node (.leaf 504778130) (.leaf 504814430)) (.node (.leaf 504850710) (.leaf 504886971))) (.node (.node (.leaf 504923212) (.leaf 504959434)) (.node (.leaf 504995636) (.leaf 505031818)))))))

def mloSub_13 : NatTree :=
  (.node (.node (.node (.node (.node (.node (.leaf 505067981) (.leaf 505104125)) (.node (.leaf 505140249) (.leaf 505176354))) (.node (.node (.leaf 505212440) (.leaf 505248506)) (.node (.leaf 505284552) (.leaf 505320579)))) (.node (.node (.node (.leaf 505356587) (.leaf 505392576)) (.node (.leaf 505428546) (.leaf 505464496))) (.node (.node (.leaf 505500426) (.leaf 505536337)) (.node (.leaf 505572229) (.leaf 505608102))))) (.node (.node (.node (.node (.leaf 505643956) (.leaf 505679790)) (.node (.leaf 505715606) (.leaf 505751403))) (.node (.node (.leaf 505787181) (.leaf 505822939)) (.node (.leaf 505858678) (.leaf 505894398)))) (.node (.node (.node (.leaf 505930100) (.leaf 505965782)) (.node (.leaf 506001445) (.leaf 506037090))) (.node (.node (.leaf 506072716) (.leaf 506108322)) (.node (.leaf 506143910) (.leaf 506179479)))))) (.node (.node (.node (.node (.node (.leaf 506215029) (.leaf 506250560)) (.node (.leaf 506286073) (.leaf 506321567))) (.node (.node (.leaf 506357041) (.leaf 506392497)) (.node (.leaf 506427935) (.leaf 506463353)))) (.node (.node (.node (.leaf 506498753) (.leaf 506534135)) (.node (.leaf 506569497) (.leaf 506604841))) (.node (.node (.leaf 506640167) (.leaf 506675473)) (.node (.leaf 506710761) (.leaf 506746031))))) (.node (.node (.node (.node (.leaf 506781282) (.leaf 506816515)) (.node (.leaf 506851729) (.leaf 506886925))) (.node (.node (.leaf 506922103) (.leaf 506957261)) (.node (.leaf 506992402) (.leaf 507027524)))) (.node (.node (.node (.leaf 507062627) (.leaf 507097713)) (.node (.leaf 507132779) (.leaf 507167828))) (.node (.node (.leaf 507202858) (.leaf 507237870)) (.node (.leaf 507272864) (.leaf 507307839)))))))

def mloSub_14 : NatTree :=
  (.node (.node (.node (.node (.node (.node (.leaf 507342797) (.leaf 507377735)) (.node (.leaf 507412657) (.leaf 507447559))) (.node (.node (.leaf 507482444) (.leaf 507517310)) (.node (.leaf 507552159) (.leaf 507586989)))) (.node (.node (.node (.leaf 507621802) (.leaf 507656596)) (.node (.leaf 507691372) (.leaf 507726130))) (.node (.node (.leaf 507760870) (.leaf 507795592)) (.node (.leaf 507830297) (.leaf 507864983))))) (.node (.node (.node (.node (.leaf 507899652) (.leaf 507934302)) (.node (.leaf 507968935) (.leaf 508003549))) (.node (.node (.leaf 508038147) (.leaf 508072725)) (.node (.leaf 508107287) (.leaf 508141830)))) (.node (.node (.node (.leaf 508176356) (.leaf 508210864)) (.node (.leaf 508245354) (.leaf 508279827))) (.node (.node (.leaf 508314281) (.leaf 508348719)) (.node (.leaf 508383138) (.leaf 508417540)))))) (.node (.node (.node (.node (.node (.leaf 508451924) (.leaf 508486290)) (.node (.leaf 508520640) (.leaf 508554970))) (.node (.node (.leaf 508589284) (.leaf 508623581)) (.node (.leaf 508657859) (.leaf 508692121)))) (.node (.node (.node (.leaf 508726364) (.leaf 508760590)) (.node (.leaf 508794800) (.leaf 508828990))) (.node (.node (.leaf 508863164) (.leaf 508897322)) (.node (.leaf 508931460) (.leaf 508965582))))) (.node (.node (.node (.node (.leaf 508999688) (.leaf 509033774)) (.node (.leaf 509067844) (.leaf 509101898))) (.node (.node (.leaf 509135932) (.leaf 509169950)) (.node (.leaf 509203952) (.leaf 509237935)))) (.node (.node (.node (.leaf 509271901) (.leaf 509305851)) (.node (.leaf 509339783) (.leaf 509373697))) (.node (.node (.leaf 509407595) (.leaf 509441477)) (.node (.leaf 509475339) (.leaf 509509185)))))))

def mloSub_15 : NatTree :=
  (.node (.node (.node (.node (.node (.node (.leaf 509543015) (.leaf 509576828)) (.node (.leaf 509610622) (.leaf 509644400))) (.node (.node (.leaf 509678162) (.leaf 509711908)) (.node (.leaf 509745634) (.leaf 509779344)))) (.node (.node (.node (.leaf 509813038) (.leaf 509846716)) (.node (.leaf 509880375) (.leaf 509914017))) (.node (.node (.leaf 509947643) (.leaf 509981253)) (.node (.leaf 510014847) (.leaf 510048421))))) (.node (.node (.node (.node (.leaf 510081979) (.leaf 510115521)) (.node (.leaf 510149047) (.leaf 510182557))) (.node (.node (.leaf 510216047) (.leaf 510249521)) (.node (.leaf 510282979) (.leaf 510316421)))) (.node (.node (.node (.leaf 510349847) (.leaf 510383257)) (.node (.leaf 510416647) (.leaf 510450021))) (.node (.node (.leaf 510483379) (.leaf 510516721)) (.node (.leaf 510550047) (.leaf 510583357)))))) (.node (.node (.node (.node (.node (.leaf 510616651) (.leaf 510649925)) (.node (.leaf 510683183) (.leaf 510716425))) (.node (.node (.leaf 510749651) (.leaf 510782861)) (.node (.leaf 510816055) (.leaf 510849233)))) (.node (.node (.node (.leaf 510882395) (.leaf 510915541)) (.node (.leaf 510948668) (.leaf 510981778))) (.node (.node (.leaf 511014872) (.leaf 511047950)) (.node (.leaf 511081012) (.leaf 511114058))))) (.node (.node (.node (.node (.leaf 511147088) (.leaf 511180102)) (.node (.leaf 511213100) (.leaf 511246082))) (.node (.node (.leaf 511279048) (.leaf 511311998)) (.node (.leaf 511344932) (.leaf 511377850)))) (.node (.node (.node (.leaf 511410752) (.leaf 511443638)) (.node (.leaf 511476508) (.leaf 511509362))) (.node (.node (.leaf 511542200) (.leaf 511575022)) (.node (.leaf 511607828) (.leaf 511640618)))))))

def mloTree : NatTree :=
  (.node (.node (.node (.node mloSub_0 mloSub_1) (.node mloSub_2 mloSub_3)) (.node (.node mloSub_4 mloSub_5) (.node mloSub_6 mloSub_7))) (.node (.node (.node mloSub_8 mloSub_9) (.node mloSub_10 mloSub_11)) (.node (.node mloSub_12 mloSub_13) (.node mloSub_14 mloSub_15))))

def mhiSub_0 : NatTree :=
  (.node (.node (.node (.node (.node (.node (.leaf 465163200) (.leaf 465228715)) (.node (.leaf 465294167) (.leaf 465359555))) (.node (.node (.leaf 465424879) (.leaf 465490139)) (.node (.leaf 465555335) (.leaf 465620467)))) (.node (.node (.node (.leaf 465685535) (.leaf 465750542)) (.node (.leaf 465815486) (.leaf 465880366))) (.node (.node (.leaf 465945184) (.leaf 466009940)) (.node (.leaf 466074632) (.leaf 466139264))))) (.node (.node (.node (.node (.leaf 466203832) (.leaf 466268339)) (.node (.leaf 466332783) (.leaf 466397166))) (.node (.node (.leaf 466461486) (.leaf 466525746)) (.node (.leaf 466589944) (.leaf 466654080)))) (.node (.node (.node (.leaf 466718156) (.leaf 466782170)) (.node (.leaf 466846123) (.leaf 466910015))) (.node (.node (.leaf 466973847) (.leaf 467037618)) (.node (.leaf 467101328) (.leaf 467164978)))))) (.node (.node (.node (.node (.node (.leaf 467228568) (.leaf 467292097)) (.node (.leaf 467355566) (.leaf 467418975))) (.node (.node (.leaf 467482325) (.leaf 467545615)) (.node (.leaf 467608845) (.leaf 467672016)))) (.node (.node (.node (.leaf 467735127) (.leaf 467798179)) (.node (.leaf 467861172) (.leaf 467924106))) (.node (.node (.leaf 467986981) (.leaf 468049797)) (.node (.leaf 468112554) (.leaf 468175252))))) (.node (.node (.node (.node (.leaf 468237893) (.leaf 468300475)) (.node (.leaf 468362998) (.leaf 468425463))) (.node (.node (.leaf 468487870) (.leaf 468550219)) (.node (.leaf 468612510) (.leaf 468674744)))) (.node (.node (.node (.leaf 468736920) (.leaf 468799038)) (.node (.leaf 468861099) (.leaf 468923103))) (.node (.node (.leaf 468985049) (.leaf 469046939)) (.node (.leaf 469108771) (.leaf 469170546)))))))

def mhiSub_1 : NatTree :=
  (.node (.node (.node (.node (.node (.node (.leaf 469232264) (.leaf 469293926)) (.node (.leaf 469355532) (.leaf 469417080))) (.node (.node (.leaf 469478572) (.leaf 469540008)) (.node (.leaf 469601388) (.leaf 469662712)))) (.node (.node (.node (.leaf 469723980) (.leaf 469785192)) (.node (.leaf 469846348) (.leaf 469907448))) (.node (.node (.leaf 469968492) (.leaf 470029482)) (.node (.leaf 470090416) (.leaf 470151294))))) (.node (.node (.node (.node (.leaf 470212118) (.leaf 470272886)) (.node (.leaf 470333600) (.leaf 470394258))) (.node (.node (.leaf 470454862) (.leaf 470515411)) (.node (.leaf 470575906) (.leaf 470636346)))) (.node (.node (.node (.leaf 470696732) (.leaf 470757064)) (.node (.leaf 470817341) (.leaf 470877564))) (.node (.node (.leaf 470937733) (.leaf 470997848)) (.node (.leaf 471057909) (.leaf 471117917)))))) (.node (.node (.node (.node (.node (.leaf 471177872) (.leaf 471237772)) (.node (.leaf 471297619) (.leaf 471357412))) (.node (.node (.leaf 471417152) (.leaf 471476840)) (.node (.leaf 471536475) (.leaf 471596056)))) (.node (.node (.node (.leaf 471655585) (.leaf 471715061)) (.node (.leaf 471774484) (.leaf 471833855))) (.node (.node (.leaf 471893173) (.leaf 471952439)) (.node (.leaf 472011652) (.leaf 472070813))))) (.node (.node (.node (.node (.leaf 472129922) (.leaf 472188979)) (.node (.leaf 472247984) (.leaf 472306938))) (.node (.node (.leaf 472365840) (.leaf 472424690)) (.node (.leaf 472483488) (.leaf 472542235)))) (.node (.node (.node (.leaf 472600931) (.leaf 472659575)) (.node (.leaf 472718168) (.leaf 472776710))) (.node (.node (.leaf 472835201) (.leaf 472893641)) (.node (.leaf 472952031) (.leaf 473010369)))))))

def mhiSub_2 : NatTree :=
  (.node (.node (.node (.node (.node (.node (.leaf 473068657) (.leaf 473126895)) (.node (.leaf 473185081) (.leaf 473243218))) (.node (.node (.leaf 473301304) (.leaf 473359340)) (.node (.leaf 473417326) (.leaf 473475261)))) (.node (.node (.node (.leaf 473533147) (.leaf 473590983)) (.node (.leaf 473648769) (.leaf 473706506))) (.node (.node (.leaf 473764192) (.leaf 473821830)) (.node (.leaf 473879417) (.leaf 473936955))))) (.node (.node (.node (.node (.leaf 473994445) (.leaf 474051884)) (.node (.leaf 474109274) (.leaf 474166616))) (.node (.node (.leaf 474223910) (.leaf 474281153)) (.node (.leaf 474338347) (.leaf 474395493)))) (.node (.node (.node (.leaf 474452591) (.leaf 474509641)) (.node (.leaf 474566643) (.leaf 474623597))) (.node (.node (.leaf 474680502) (.leaf 474737356)) (.node (.leaf 474794162) (.leaf 474850920)))))) (.node (.node (.node (.node (.node (.leaf 474907630) (.leaf 474964292)) (.node (.leaf 475020909) (.leaf 475077479))) (.node (.node (.leaf 475134001) (.leaf 475190475)) (.node (.leaf 475246901) (.leaf 475303279)))) (.node (.node (.node (.leaf 475359609) (.leaf 475415891)) (.node (.leaf 475472129) (.leaf 475528319))) (.node (.node (.leaf 475584461) (.leaf 475640555)) (.node (.leaf 475696605) (.leaf 475752607))))) (.node (.node (.node (.node (.leaf 475808561) (.leaf 475864471)) (.node (.leaf 475920333) (.leaf 475976148))) (.node (.node (.leaf 476031918) (.leaf 476087640)) (.node (.leaf 476143318) (.leaf 476198948)))) (.node (.node (.node (.leaf 476254533) (.leaf 476310071)) (.node (.leaf 476365564) (.leaf 476421010))) (.node (.node (.leaf 476476412) (.leaf 476531767)) (.node (.leaf 476587077) (.leaf 476642341)))))))

def mhiSub_3 : NatTree :=
  (.node (.node (.node (.node (.node (.node (.leaf 476697559) (.leaf 476752733)) (.node (.leaf 476807861) (.leaf 476862943))) (.node (.node (.leaf 476917981) (.leaf 476972973)) (.node (.leaf 477027920) (.leaf 477082822)))) (.node (.node (.node (.leaf 477137680) (.leaf 477192493)) (.node (.leaf 477247261) (.leaf 477301984))) (.node (.node (.leaf 477356663) (.leaf 477411297)) (.node (.leaf 477465887) (.leaf 477520433))))) (.node (.node (.node (.node (.leaf 477574934) (.leaf 477629391)) (.node (.leaf 477683804) (.leaf 477738173))) (.node (.node (.leaf 477792498) (.leaf 477846779)) (.node (.leaf 477901016) (.leaf 477955209)))) (.node (.node (.node (.leaf 478009358) (.leaf 478063464)) (.node (.leaf 478117526) (.leaf 478171545))) (.node (.node (.leaf 478225520) (.leaf 478279452)) (.node (.leaf 478333340) (.leaf 478387185)))))) (.node (.node (.node (.node (.node (.leaf 478440987) (.leaf 478494746)) (.node (.leaf 478548462) (.leaf 478602135))) (.node (.node (.leaf 478655766) (.leaf 478709353)) (.node (.leaf 478762897) (.leaf 478816398)))) (.node (.node (.node (.leaf 478869857) (.leaf 478923273)) (.node (.leaf 478976648) (.leaf 479029980))) (.node (.node (.leaf 479083269) (.leaf 479136516)) (.node (.leaf 479189721) (.leaf 479242884))))) (.node (.node (.node (.node (.leaf 479296004) (.leaf 479349083)) (.node (.leaf 479402120) (.leaf 479455115))) (.node (.node (.leaf 479508068) (.leaf 479560980)) (.node (.leaf 479613850) (.leaf 479666678)))) (.node (.node (.node (.leaf 479719465) (.leaf 479772210)) (.node (.leaf 479824914) (.leaf 479877576))) (.node (.node (.leaf 479930197) (.leaf 479982777)) (.node (.leaf 480035315) (.leaf 480087813)))))))

def mhiSub_4 : NatTree :=
  (.node (.node (.node (.node (.node (.node (.leaf 480140269) (.leaf 480192685)) (.node (.leaf 480245059) (.leaf 480297393))) (.node (.node (.leaf 480349686) (.leaf 480401938)) (.node (.leaf 480454150) (.leaf 480506321)))) (.node (.node (.node (.leaf 480558451) (.leaf 480610541)) (.node (.leaf 480662591) (.leaf 480714601))) (.node (.node (.leaf 480766570) (.leaf 480818498)) (.node (.leaf 480870386) (.leaf 480922234))))) (.node (.node (.node (.node (.leaf 480974042) (.leaf 481025810)) (.node (.leaf 481077538) (.leaf 481129226))) (.node (.node (.leaf 481180876) (.leaf 481232486)) (.node (.leaf 481284056) (.leaf 481335586)))) (.node (.node (.node (.leaf 481387076) (.leaf 481438527)) (.node (.leaf 481489939) (.leaf 481541311))) (.node (.node (.leaf 481592644) (.leaf 481643938)) (.node (.leaf 481695192) (.leaf 481746408)))))) (.node (.node (.node (.node (.node (.leaf 481797584) (.leaf 481848722)) (.node (.leaf 481899820) (.leaf 481950880))) (.node (.node (.leaf 482001901) (.leaf 482052883)) (.node (.leaf 482103826) (.leaf 482154731)))) (.node (.node (.node (.leaf 482205597) (.leaf 482256425)) (.node (.leaf 482307214) (.leaf 482357964))) (.node (.node (.leaf 482408677) (.leaf 482459351)) (.node (.leaf 482509987) (.leaf 482560585))))) (.node (.node (.node (.node (.leaf 482611144) (.leaf 482661666)) (.node (.leaf 482712149) (.leaf 482762595))) (.node (.node (.leaf 482813002) (.leaf 482863372)) (.node (.leaf 482913704) (.leaf 482963998)))) (.node (.node (.node (.leaf 483014255) (.leaf 483064474)) (.node (.leaf 483114656) (.leaf 483164801))) (.node (.node (.leaf 483214907) (.leaf 483264976)) (.node (.leaf 483315007) (.leaf 483365001)))))))

def mhiSub_5 : NatTree :=
  (.node (.node (.node (.node (.node (.node (.leaf 483414959) (.leaf 483464880)) (.node (.leaf 483514763) (.leaf 483564609))) (.node (.node (.leaf 483614418) (.leaf 483664191)) (.node (.leaf 483713926) (.leaf 483763624)))) (.node (.node (.node (.leaf 483813286) (.leaf 483862911)) (.node (.leaf 483912500) (.leaf 483962051))) (.node (.node (.leaf 484011566) (.leaf 484061045)) (.node (.leaf 484110487) (.leaf 484159893))))) (.node (.node (.node (.node (.leaf 484209262) (.leaf 484258595)) (.node (.leaf 484307892) (.leaf 484357153))) (.node (.node (.leaf 484406378) (.leaf 484455567)) (.node (.leaf 484504720) (.leaf 484553837)))) (.node (.node (.node (.leaf 484602918) (.leaf 484651963)) (.node (.leaf 484700972) (.leaf 484749945))) (.node (.node (.leaf 484798882) (.leaf 484847784)) (.node (.leaf 484896650) (.leaf 484945481)))))) (.node (.node (.node (.node (.node (.leaf 484994276) (.leaf 485043036)) (.node (.leaf 485091760) (.leaf 485140449))) (.node (.node (.leaf 485189103) (.leaf 485237721)) (.node (.leaf 485286305) (.leaf 485334853)))) (.node (.node (.node (.leaf 485383366) (.leaf 485431844)) (.node (.leaf 485480287) (.leaf 485528695))) (.node (.node (.leaf 485577068) (.leaf 485625406)) (.node (.leaf 485673710) (.leaf 485721978))))) (.node (.node (.node (.node (.leaf 485770212) (.leaf 485818412)) (.node (.leaf 485866576) (.leaf 485914706))) (.node (.node (.leaf 485962802) (.leaf 486010863)) (.node (.leaf 486058891) (.leaf 486106883)))) (.node (.node (.node (.leaf 486154842) (.leaf 486202766)) (.node (.leaf 486250656) (.leaf 486298512))) (.node (.node (.leaf 486346333) (.leaf 486394121)) (.node (.leaf 486441874) (.leaf 486489594)))))))

def mhiSub_6 : NatTree :=
  (.node (.node (.node (.node (.node (.node (.leaf 486537279) (.leaf 486584931)) (.node (.leaf 486632549) (.leaf 486680133))) (.node (.node (.leaf 486727684) (.leaf 486775200)) (.node (.leaf 486822684) (.leaf 486870133)))) (.node (.node (.node (.leaf 486917549) (.leaf 486964933)) (.node (.leaf 487012281) (.leaf 487059597))) (.node (.node (.leaf 487106881) (.leaf 487154129)) (.node (.leaf 487201345) (.leaf 487248529))))) (.node (.node (.node (.node (.leaf 487295678) (.leaf 487342794)) (.node (.leaf 487389878) (.leaf 487436930))) (.node (.node (.leaf 487483946) (.leaf 487530930)) (.node (.leaf 487577882) (.leaf 487624802)))) (.node (.node (.node (.leaf 487671689) (.leaf 487718541)) (.node (.leaf 487765361) (.leaf 487812149))) (.node (.node (.leaf 487858905) (.leaf 487905629)) (.node (.leaf 487952321) (.leaf 487998979)))))) (.node (.node (.node (.node (.node (.leaf 488045603) (.leaf 488092195)) (.node (.leaf 488138755) (.leaf 488185283))) (.node (.node (.leaf 488231779) (.leaf 488278243)) (.node (.leaf 488324675) (.leaf 488371075)))) (.node (.node (.node (.leaf 488417443) (.leaf 488463779)) (.node (.leaf 488510083) (.leaf 488556355))) (.node (.node (.leaf 488602595) (.leaf 488648803)) (.node (.leaf 488694979) (.leaf 488741123))))) (.node (.node (.node (.node (.leaf 488787235) (.leaf 488833315)) (.node (.leaf 488879363) (.leaf 488925383))) (.node (.node (.leaf 488971371) (.leaf 489017327)) (.node (.leaf 489063251) (.leaf 489109143)))) (.node (.node (.node (.leaf 489155003) (.leaf 489200831)) (.node (.leaf 489246631) (.leaf 489292399))) (.node (.node (.leaf 489338135) (.leaf 489383839)) (.node (.leaf 489429512) (.leaf 489475156)))))))

def mhiSub_7 : NatTree :=
  (.node (.node (.node (.node (.node (.node (.leaf 489520768) (.leaf 489566348)) (.node (.leaf 489611897) (.leaf 489657417))) (.node (.node (.leaf 489702905) (.leaf 489748361)) (.node (.leaf 489793788) (.leaf 489839184)))) (.node (.node (.node (.leaf 489884548) (.leaf 489929883)) (.node (.leaf 489975187) (.leaf 490020459))) (.node (.node (.leaf 490065703) (.leaf 490110915)) (.node (.leaf 490156096) (.leaf 490201248))))) (.node (.node (.node (.node (.leaf 490246368) (.leaf 490291460)) (.node (.leaf 490336520) (.leaf 490381550))) (.node (.node (.leaf 490426550) (.leaf 490471520)) (.node (.leaf 490516460) (.leaf 490561369)))) (.node (.node (.node (.leaf 490606249) (.leaf 490651098)) (.node (.leaf 490695918) (.leaf 490740708))) (.node (.node (.leaf 490785468) (.leaf 490830198)) (.node (.leaf 490874898) (.leaf 490919569)))))) (.node (.node (.node (.node (.node (.leaf 490964209) (.leaf 491008821)) (.node (.leaf 491053402) (.leaf 491097954))) (.node (.node (.leaf 491142477) (.leaf 491186969)) (.node (.leaf 491231433) (.leaf 491275867)))) (.node (.node (.node (.leaf 491320271) (.leaf 491364647)) (.node (.leaf 491408993) (.leaf 491453309))) (.node (.node (.leaf 491497597) (.leaf 491541855)) (.node (.leaf 491586084) (.leaf 491630284))))) (.node (.node (.node (.node (.leaf 491674455) (.leaf 491718597)) (.node (.leaf 491762709) (.leaf 491806793))) (.node (.node (.leaf 491850848) (.leaf 491894874)) (.node (.leaf 491938871) (.leaf 491982839)))) (.node (.node (.node (.leaf 492026779) (.leaf 492070690)) (.node (.leaf 492114572) (.leaf 492158425))) (.node (.node (.leaf 492202249) (.leaf 492246045)) (.node (.leaf 492289813) (.leaf 492333552)))))))

def mhiSub_8 : NatTree :=
  (.node (.node (.node (.node (.node (.node (.leaf 492377263) (.leaf 492420945)) (.node (.leaf 492464599) (.leaf 492508224))) (.node (.node (.leaf 492551821) (.leaf 492595389)) (.node (.leaf 492638929) (.leaf 492682441)))) (.node (.node (.node (.leaf 492725925) (.leaf 492769381)) (.node (.leaf 492812809) (.leaf 492856209))) (.node (.node (.leaf 492899581) (.leaf 492942924)) (.node (.leaf 492986239) (.leaf 493029527))))) (.node (.node (.node (.node (.leaf 493072787) (.leaf 493116019)) (.node (.leaf 493159223) (.leaf 493202399))) (.node (.node (.leaf 493245548) (.leaf 493288669)) (.node (.leaf 493331762) (.leaf 493374827)))) (.node (.node (.node (.leaf 493417865) (.leaf 493460875)) (.node (.leaf 493503858) (.leaf 493546813))) (.node (.node (.leaf 493589740) (.leaf 493632640)) (.node (.leaf 493675513) (.leaf 493718359)))))) (.node (.node (.node (.node (.node (.leaf 493761177) (.leaf 493803968)) (.node (.leaf 493846731) (.leaf 493889468))) (.node (.node (.leaf 493932177) (.leaf 493974859)) (.node (.leaf 494017514) (.leaf 494060141)))) (.node (.node (.node (.leaf 494102742) (.leaf 494145316)) (.node (.leaf 494187863) (.leaf 494230382))) (.node (.node (.leaf 494272875) (.leaf 494315341)) (.node (.leaf 494357780) (.leaf 494400193))))) (.node (.node (.node (.node (.leaf 494442579) (.leaf 494484938)) (.node (.leaf 494527269) (.leaf 494569574))) (.node (.node (.leaf 494611852) (.leaf 494654104)) (.node (.leaf 494696330) (.leaf 494738529)))) (.node (.node (.node (.leaf 494780702) (.leaf 494822848)) (.node (.leaf 494864967) (.leaf 494907060))) (.node (.node (.leaf 494949126) (.leaf 494991167)) (.node (.leaf 495033181) (.leaf 495075168)))))))

def mhiSub_9 : NatTree :=
  (.node (.node (.node (.node (.node (.node (.leaf 495117130) (.leaf 495159065)) (.node (.leaf 495200974) (.leaf 495242857))) (.node (.node (.leaf 495284714) (.leaf 495326544)) (.node (.leaf 495368349) (.leaf 495410127)))) (.node (.node (.node (.leaf 495451880) (.leaf 495493606)) (.node (.leaf 495535307) (.leaf 495576982))) (.node (.node (.leaf 495618631) (.leaf 495660254)) (.node (.leaf 495701852) (.leaf 495743423))))) (.node (.node (.node (.node (.leaf 495784969) (.leaf 495826489)) (.node (.leaf 495867983) (.leaf 495909452))) (.node (.node (.leaf 495950895) (.leaf 495992313)) (.node (.leaf 496033705) (.leaf 496075071)))) (.node (.node (.node (.leaf 496116412) (.leaf 496157728)) (.node (.leaf 496199018) (.leaf 496240283))) (.node (.node (.leaf 496281522) (.leaf 496322736)) (.node (.leaf 496363925) (.leaf 496405089)))))) (.node (.node (.node (.node (.node (.leaf 496446227) (.leaf 496487341)) (.node (.leaf 496528429) (.leaf 496569492))) (.node (.node (.leaf 496610530) (.leaf 496651543)) (.node (.leaf 496692531) (.leaf 496733493)))) (.node (.node (.node (.leaf 496774431) (.leaf 496815344)) (.node (.leaf 496856232) (.leaf 496897094))) (.node (.node (.leaf 496937932) (.leaf 496978746)) (.node (.leaf 497019534) (.leaf 497060298))))) (.node (.node (.node (.node (.leaf 497101036) (.leaf 497141750)) (.node (.leaf 497182440) (.leaf 497223105))) (.node (.node (.leaf 497263745) (.leaf 497304361)) (.node (.leaf 497344952) (.leaf 497385518)))) (.node (.node (.node (.leaf 497426060) (.leaf 497466578)) (.node (.leaf 497507072) (.leaf 497547540))) (.node (.node (.leaf 497587984) (.leaf 497628404)) (.node (.leaf 497668800) (.leaf 497709172)))))))

def mhiSub_10 : NatTree :=
  (.node (.node (.node (.node (.node (.node (.leaf 497749519) (.leaf 497789841)) (.node (.leaf 497830139) (.leaf 497870413))) (.node (.node (.leaf 497910663) (.leaf 497950889)) (.node (.leaf 497991091) (.leaf 498031269)))) (.node (.node (.node (.leaf 498071423) (.leaf 498111553)) (.node (.leaf 498151659) (.leaf 498191741))) (.node (.node (.leaf 498231799) (.leaf 498271833)) (.node (.leaf 498311843) (.leaf 498351829))))) (.node (.node (.node (.node (.leaf 498391791) (.leaf 498431729)) (.node (.leaf 498471645) (.leaf 498511537))) (.node (.node (.leaf 498551405) (.leaf 498591249)) (.node (.leaf 498631069) (.leaf 498670865)))) (.node (.node (.node (.leaf 498710639) (.leaf 498750389)) (.node (.leaf 498790115) (.leaf 498829817))) (.node (.node (.leaf 498869497) (.leaf 498909153)) (.node (.leaf 498948785) (.leaf 498988393)))))) (.node (.node (.node (.node (.node (.leaf 499027979) (.leaf 499067541)) (.node (.leaf 499107080) (.leaf 499146596))) (.node (.node (.leaf 499186088) (.leaf 499225557)) (.node (.leaf 499265003) (.leaf 499304426)))) (.node (.node (.node (.leaf 499343826) (.leaf 499383202)) (.node (.leaf 499422556) (.leaf 499461886))) (.node (.node (.leaf 499501194) (.leaf 499540478)) (.node (.leaf 499579739) (.leaf 499618977))))) (.node (.node (.node (.node (.leaf 499658193) (.leaf 499697385)) (.node (.leaf 499736555) (.leaf 499775702))) (.node (.node (.leaf 499814826) (.leaf 499853927)) (.node (.leaf 499893005) (.leaf 499932061)))) (.node (.node (.node (.leaf 499971094) (.leaf 500010104)) (.node (.leaf 500049092) (.leaf 500088057))) (.node (.node (.leaf 500126999) (.leaf 500165919)) (.node (.leaf 500204816) (.leaf 500243691)))))))

def mhiSub_11 : NatTree :=
  (.node (.node (.node (.node (.node (.node (.leaf 500282543) (.leaf 500321373)) (.node (.leaf 500360181) (.leaf 500398966))) (.node (.node (.leaf 500437729) (.leaf 500476469)) (.node (.leaf 500515187) (.leaf 500553883)))) (.node (.node (.node (.leaf 500592556) (.leaf 500631207)) (.node (.leaf 500669835) (.leaf 500708442))) (.node (.node (.leaf 500747026) (.leaf 500785588)) (.node (.leaf 500824128) (.leaf 500862646))))) (.node (.node (.node (.node (.leaf 500901142) (.leaf 500939615)) (.node (.leaf 500978067) (.leaf 501016496))) (.node (.node (.leaf 501054904) (.leaf 501093289)) (.node (.leaf 501131653) (.leaf 501169994)))) (.node (.node (.node (.leaf 501208314) (.leaf 501246612)) (.node (.leaf 501284888) (.leaf 501323143))) (.node (.node (.leaf 501361375) (.leaf 501399586)) (.node (.leaf 501437775) (.leaf 501475942)))))) (.node (.node (.node (.node (.node (.leaf 501514087) (.leaf 501552211)) (.node (.leaf 501590314) (.leaf 501628394))) (.node (.node (.leaf 501666453) (.leaf 501704490)) (.node (.leaf 501742506) (.leaf 501780501)))) (.node (.node (.node (.leaf 501818474) (.leaf 501856426)) (.node (.leaf 501894356) (.leaf 501932264))) (.node (.node (.leaf 501970151) (.leaf 502008016)) (.node (.leaf 502045860) (.leaf 502083683))))) (.node (.node (.node (.node (.leaf 502121484) (.leaf 502159264)) (.node (.leaf 502197023) (.leaf 502234762))) (.node (.node (.leaf 502272479) (.leaf 502310175)) (.node (.leaf 502347850) (.leaf 502385503)))) (.node (.node (.node (.leaf 502423135) (.leaf 502460746)) (.node (.leaf 502498337) (.leaf 502535906))) (.node (.node (.leaf 502573454) (.leaf 502610981)) (.node (.leaf 502648487) (.leaf 502685972)))))))

def mhiSub_12 : NatTree :=
  (.node (.node (.node (.node (.node (.node (.leaf 502723436) (.leaf 502760879)) (.node (.leaf 502798302) (.leaf 502835703))) (.node (.node (.leaf 502873084) (.leaf 502910444)) (.node (.leaf 502947783) (.leaf 502985102)))) (.node (.node (.node (.leaf 503022399) (.leaf 503059676)) (.node (.leaf 503096932) (.leaf 503134168))) (.node (.node (.leaf 503171383) (.leaf 503208578)) (.node (.leaf 503245751) (.leaf 503282904))))) (.node (.node (.node (.node (.leaf 503320037) (.leaf 503357149)) (.node (.leaf 503394241) (.leaf 503431312))) (.node (.node (.leaf 503468363) (.leaf 503505393)) (.node (.leaf 503542403) (.leaf 503579392)))) (.node (.node (.node (.leaf 503616361) (.leaf 503653310)) (.node (.leaf 503690238) (.leaf 503727146))) (.node (.node (.leaf 503764034) (.leaf 503800901)) (.node (.leaf 503837748) (.leaf 503874575)))))) (.node (.node (.node (.node (.node (.leaf 503911382) (.leaf 503948169)) (.node (.leaf 503984935) (.leaf 504021681))) (.node (.node (.leaf 504058407) (.leaf 504095113)) (.node (.leaf 504131799) (.leaf 504168465)))) (.node (.node (.node (.leaf 504205111) (.leaf 504241737)) (.node (.leaf 504278343) (.leaf 504314929))) (.node (.node (.leaf 504351495) (.leaf 504388041)) (.node (.leaf 504424567) (.leaf 504461073))))) (.node (.node (.node (.node (.leaf 504497560) (.leaf 504534027)) (.node (.leaf 504570474) (.leaf 504606901))) (.node (.node (.leaf 504643308) (.leaf 504679696)) (.node (.leaf 504716064) (.leaf 504752412)))) (.node (.node (.node (.leaf 504788741) (.leaf 504825050)) (.node (.leaf 504861339) (.leaf 504897609))) (.node (.node (.leaf 504933859) (.leaf 504970089)) (.node (.leaf 505006300) (.leaf 505042491)))))))

def mhiSub_13 : NatTree :=
  (.node (.node (.node (.node (.node (.node (.leaf 505078663) (.leaf 505114816)) (.node (.leaf 505150949) (.leaf 505187063))) (.node (.node (.leaf 505223157) (.leaf 505259232)) (.node (.leaf 505295287) (.leaf 505331323)))) (.node (.node (.node (.leaf 505367340) (.leaf 505403338)) (.node (.leaf 505439316) (.leaf 505475275))) (.node (.node (.leaf 505511214) (.leaf 505547134)) (.node (.leaf 505583035) (.leaf 505618917))))) (.node (.node (.node (.node (.leaf 505654779) (.leaf 505690622)) (.node (.leaf 505726447) (.leaf 505762253))) (.node (.node (.leaf 505798039) (.leaf 505833806)) (.node (.leaf 505869554) (.leaf 505905283)))) (.node (.node (.node (.leaf 505940993) (.leaf 505976684)) (.node (.leaf 506012356) (.leaf 506048010))) (.node (.node (.leaf 506083644) (.leaf 506119259)) (.node (.leaf 506154856) (.leaf 506190434)))))) (.node (.node (.node (.node (.node (.leaf 506225992) (.leaf 506261532)) (.node (.leaf 506297054) (.leaf 506332556))) (.node (.node (.leaf 506368039) (.leaf 506403504)) (.node (.leaf 506438950) (.leaf 506474377)))) (.node (.node (.node (.leaf 506509786) (.leaf 506545176)) (.node (.leaf 506580547) (.leaf 506615900))) (.node (.node (.leaf 506651234) (.leaf 506686549)) (.node (.leaf 506721846) (.leaf 506757124))))) (.node (.node (.node (.node (.leaf 506792384) (.leaf 506827626)) (.node (.leaf 506862848) (.leaf 506898053))) (.node (.node (.leaf 506933239) (.leaf 506968406)) (.node (.leaf 507003556) (.leaf 507038686)))) (.node (.node (.node (.leaf 507073798) (.leaf 507108892)) (.node (.leaf 507143967) (.leaf 507179025))) (.node (.node (.leaf 507214063) (.leaf 507249084)) (.node (.leaf 507284086) (.leaf 507319070)))))))

def mhiSub_14 : NatTree :=
  (.node (.node (.node (.node (.node (.node (.leaf 507354036) (.leaf 507388983)) (.node (.leaf 507423913) (.leaf 507458824))) (.node (.node (.leaf 507493718) (.leaf 507528592)) (.node (.leaf 507563450) (.leaf 507598288)))) (.node (.node (.node (.leaf 507633110) (.leaf 507667912)) (.node (.leaf 507702697) (.leaf 507737463))) (.node (.node (.leaf 507772212) (.leaf 507806942)) (.node (.leaf 507841656) (.leaf 507876350))))) (.node (.node (.node (.node (.leaf 507911028) (.leaf 507945686)) (.node (.leaf 507980328) (.leaf 508014950))) (.node (.node (.leaf 508049556) (.leaf 508084143)) (.node (.leaf 508118713) (.leaf 508153265)))) (.node (.node (.node (.leaf 508187799) (.leaf 508222316)) (.node (.leaf 508256814) (.leaf 508291296))) (.node (.node (.leaf 508325758) (.leaf 508360204)) (.node (.leaf 508394632) (.leaf 508429042)))))) (.node (.node (.node (.node (.node (.leaf 508463435) (.leaf 508497809)) (.node (.leaf 508532167) (.leaf 508566506))) (.node (.node (.leaf 508600828) (.leaf 508635134)) (.node (.leaf 508669420) (.leaf 508703690)))) (.node (.node (.node (.leaf 508737942) (.leaf 508772176)) (.node (.leaf 508806394) (.leaf 508840593))) (.node (.node (.leaf 508874775) (.leaf 508908941)) (.node (.leaf 508943088) (.leaf 508977218))))) (.node (.node (.node (.node (.leaf 509011332) (.leaf 509045427)) (.node (.leaf 509079505) (.leaf 509113567))) (.node (.node (.leaf 509147610) (.leaf 509181636)) (.node (.leaf 509215646) (.leaf 509249638)))) (.node (.node (.node (.leaf 509283612) (.leaf 509317570)) (.node (.leaf 509351511) (.leaf 509385433))) (.node (.node (.leaf 509419339) (.leaf 509453229)) (.node (.leaf 509487100) (.leaf 509520954)))))))

def mhiSub_15 : NatTree :=
  (.node (.node (.node (.node (.node (.node (.leaf 509554792) (.leaf 509588614)) (.node (.leaf 509622416) (.leaf 509656202))) (.node (.node (.leaf 509689972) (.leaf 509723726)) (.node (.leaf 509757461) (.leaf 509791179)))) (.node (.node (.node (.leaf 509824881) (.leaf 509858567)) (.node (.leaf 509892235) (.leaf 509925885))) (.node (.node (.leaf 509959519) (.leaf 509993137)) (.node (.leaf 510026739) (.leaf 510060322))))) (.node (.node (.node (.node (.leaf 510093888) (.leaf 510127438)) (.node (.leaf 510160972) (.leaf 510194490))) (.node (.node (.leaf 510227989) (.leaf 510261471)) (.node (.leaf 510294937) (.leaf 510328387)))) (.node (.node (.node (.leaf 510361821) (.leaf 510395239)) (.node (.leaf 510428638) (.leaf 510462020))) (.node (.node (.leaf 510495386) (.leaf 510528736)) (.node (.leaf 510562070) (.leaf 510595388)))))) (.node (.node (.node (.node (.node (.leaf 510628690) (.leaf 510661973)) (.node (.leaf 510695239) (.leaf 510728489))) (.node (.node (.leaf 510761723) (.leaf 510794941)) (.node (.leaf 510828143) (.leaf 510861329)))) (.node (.node (.node (.leaf 510894499) (.leaf 510927653)) (.node (.leaf 510960789) (.leaf 510993907))) (.node (.node (.leaf 511027009) (.leaf 511060095)) (.node (.leaf 511093165) (.leaf 511126219))))) (.node (.node (.node (.node (.leaf 511159257) (.leaf 511192279)) (.node (.leaf 511225285) (.leaf 511258275))) (.node (.node (.leaf 511291249) (.leaf 511324207)) (.node (.leaf 511357149) (.leaf 511390075)))) (.node (.node (.node (.leaf 511422985) (.leaf 511455879)) (.node (.leaf 511488757) (.leaf 511521619))) (.node (.node (.leaf 511554465) (.leaf 511587295)) (.node (.leaf 511620109) (.leaf 511652907)))))))

def mhiTree : NatTree :=
  (.node (.node (.node (.node mhiSub_0 mhiSub_1) (.node mhiSub_2 mhiSub_3)) (.node (.node mhiSub_4 mhiSub_5) (.node mhiSub_6 mhiSub_7))) (.node (.node (.node mhiSub_8 mhiSub_9) (.node mhiSub_10 mhiSub_11)) (.node (.node mhiSub_12 mhiSub_13) (.node mhiSub_14 mhiSub_15))))

def mhi1024Val : ℕ := 511685689

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
private theorem mloTree_valid :
    checkTreeRec (fun i => dlogLo (1024 + i)) 10 mloTree 0 (10 * L2_LO) = (true, 511673392) := rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
private theorem mhiTree_valid :
    checkTreeRec (fun i => dlogHi (1024 + i)) 10 mhiTree 0 (10 * L2_HI) = (true, 511685689) := rfl

private theorem mloTree_get (i : ℕ) (hi : i < 1024) : mloTree.get 10 i = mLoVal i := by
  have h := checkTreeRec_sound (fun j => dlogLo (1024 + j)) mLoVal (fun _ => rfl)
    10 mloTree 0 (10 * L2_LO) rfl (by rw [mloTree_valid])
  simpa using h.2 i hi

private theorem mhiTree_get_and_1024 :
    mhi1024Val = mHiVal 1024 ∧ ∀ i < 1024, mhiTree.get 10 i = mHiVal i := by
  have h := checkTreeRec_sound (fun j => dlogHi (1024 + j)) mHiVal (fun _ => rfl)
    10 mhiTree 0 (10 * L2_HI) rfl (by rw [mhiTree_valid])
  rw [mhiTree_valid] at h
  exact ⟨by simpa [mhi1024Val] using h.1, fun i hi => by simpa using h.2 i hi⟩

def lloFast (n : ℕ) : ℕ := logLoNat mloTree n
def lhiFast (n : ℕ) : ℕ := logHiNat mhiTree mhi1024Val n

theorem lloFast_le_log (n : ℕ) (hn1 : 1 ≤ n) (hn2 : n ≤ 90000) :
    (lloFast n : ℝ) / (LOG_SCALE : ℝ) ≤ Real.log (n : ℝ) :=
  logLoNat_le_log mloTree_get hn1 (by omega)

theorem log_le_lhiFast (n : ℕ) (hn1 : 1 ≤ n) (hn2 : n ≤ 18500) :
    Real.log (n : ℝ) ≤ (lhiFast n : ℝ) / (LOG_SCALE : ℝ) :=
  log_le_logHiNat mhiTree_get_and_1024.2 mhiTree_get_and_1024.1 hn1 (by omega)

/-! ## 2. Balanced Key-Value BST (O(1) 10-Hop Lookups, Zero Sortedness Proof Needed!) -/

inductive KvTree (α : Type) where
  | nil
  | node (k : ℕ) (v : α) (l r : KvTree α)
deriving DecidableEq

def KvTree.find {α : Type} (key : ℕ) : KvTree α → Option α
  | .nil => none
  | .node k v l r =>
    if key == k then some v
    else if fastLt key k then l.find key
    else r.find key

def KvTree.toList {α : Type} : KvTree α → List (ℕ × α)
  | .nil => []
  | .node k v l r => l.toList ++ (k, v) :: r.toList

theorem KvTree.mem_toList_of_find {α : Type} {key : ℕ} {val : α} :
    ∀ {t : KvTree α}, t.find key = some val → (key, val) ∈ t.toList
  | .nil, h => by simp [KvTree.find] at h
  | .node k v l r, h => by
    unfold KvTree.find at h
    by_cases hk : key = k
    · have hbeq : (key == k) = true := beq_iff_eq.mpr hk
      rw [hbeq] at h; simp only [↓reduceIte, Option.some.injEq] at h
      subst hk; subst h
      simp [KvTree.toList]
    · have hbeq : (key == k) = false := beq_false_of_ne hk
      rw [hbeq] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
      by_cases hlt : fastLt key k = true
      · rw [ite_eq_left hlt] at h
        have ih := KvTree.mem_toList_of_find h
        exact List.mem_append_left _ ih
      · rw [ite_eq_right hlt] at h
        have ih := KvTree.mem_toList_of_find h
        exact List.mem_append_right _ (List.mem_cons_of_mem _ ih)

/-! ## 3. Pass A: 19 Prime/Factorial Chunks (`1..18,500`) -/

private def pCk_0 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [
  (7, 4, 358827346, 0, 0), (11, 5, 519744371, 160923046, 0),
  (318, 66, 20132244639, 60889911783, 56062220403), (319, 66, 20132244639, 61276815578, 56288201152),
  (320, 66, 20132244639, 61276815578, 56288201152), (321, 66, 20132244639, 61590408495, 56601794069),
  (322, 66, 20132244639, 61800831349, 56812216923), (323, 66, 20132244639, 62188565344, 57199950918),
  (324, 66, 20132244639, 62188565344, 57199950918), (325, 66, 20132244639, 62360700630, 57372086204),
  (326, 66, 20132244639, 62702538749, 57713924323), (327, 66, 20132244639, 63017374615, 58028760189),
  (329, 66, 20132244639, 63524973218, 58536358792), (330, 66, 20132244639, 63685896264, 58536358792),
  (331, 67, 20521615754, 64075272303, 58925734831), (333, 67, 20521615754, 64614144206, 59464606734),
  (334, 67, 20521615754, 64957609504, 59808072032), (336, 67, 20521615754, 65239782121, 60090244649),
  (337, 68, 20912192289, 65630363901, 60480826429), (340, 68, 20912192289, 66482023584, 61332486112),
  (341, 68, 20912192289, 66873403508, 61562942990), (345, 68, 20912192289, 67533838688, 62223378170),
  (346, 68, 20912192289, 67879673097, 62569212579), (348, 69, 21304730955, 68498198276, 63187737758),
  (349, 70, 21697655254, 68891128440, 63580667922), (352, 70, 21697655254, 69224186772, 63752803208),
  (353, 71, 22091344234, 69617881818, 64146498254), (357, 71, 22091344234, 70668955613, 65197572049),
  (358, 71, 22091344234, 71017078345, 65545694781), (361, 72, 22486164141, 71807103902, 66335720338),
  (362, 72, 22486164141, 72155972388, 66684588824), (366, 72, 22486164141, 73213764775, 67420535119),
  (367, 73, 22882462895, 73610070272, 67816840616), (372, 73, 22882462895, 74808938412, 69015708756),
  (373, 74, 23279849784, 75206332324, 69413102668), (378, 74, 23279849784, 76213888369, 70259735667),
  (379, 75, 23678307446, 76612353328, 70658200626), (382, 75, 23678307446, 77487524776, 71533372074),
  (383, 76, 24077469581, 77886694387, 71932541685), (388, 76, 24077469581, 78960214593, 72845138845),
  (389, 77, 24477674750, 79360427503, 73245351755), (396, 77, 24477674750, 81068996751, 74792997957),
  (397, 78, 24879245877, 81470575965, 75194577171), (402, 79, 25281489697, 82707832048, 76431833254),
  (403, 79, 25281489697, 83110424212, 76834425418), (409, 80, 25685059001, 84643085977, 78206164137),
  (410, 80, 25685059001, 84892301966, 78455380126), (418, 80, 25685059001, 87175931620, 80578086734),
  (419, 81, 26090249169, 87581130781, 80983285895), (428, 82, 26495758863, 89936313981, 83338469095),
  (429, 82, 26495758863, 90269372313, 83510604381), (437, 84, 27310239310, 92515580438, 85756812506),
  (438, 84, 27310239310, 92803509607, 86044741675), (445, 86, 28127485871, 94687524976, 87767833998),
  (446, 86, 28127485871, 95050399154, 88130708176), (456, 87, 28537316175, 97593951959, 90513337935),
  (457, 88, 28948331510, 98004977728, 90924363704), (465, 90, 29771822175, 100211063650, 92969526580),
  (466, 90, 29771822175, 100576882033, 93335344963), (476, 91, 30184289961, 103409316873, 96006856757),
  (477, 91, 30184289961, 103675763257, 96273303141), (487, 93, 31013741820, 106494584574, 98770278366),
  (488, 93, 31013741820, 106770466414, 99046160206), (498, 94, 31429572344, 109537203127, 101651973873),
  (499, 95, 31846487347, 109954130008, 102068900754), (512, 97, 32682184494, 113332623194, 105286470894),
  (513, 97, 32682184494, 113530222839, 105484070539), (526, 99, 33522073774, 117412646157, 109205570811),
  (527, 99, 33522073774, 117833237385, 109626162039), (544, 100, 33944417433, 122692844813, 114163923375),
  (545, 100, 33944417433, 123007680679, 114478759241), (562, 102, 34791800491, 128056758730, 119205991200),
  (563, 103, 35216818744, 128481778886, 119631011356), (580, 106, 36495179681, 133302910097, 124291219521),
  (581, 106, 36495179681, 133599455965, 124587765389), (600, 109, 37780677899, 139183834210, 129850297542),
  (601, 110, 38210078764, 139613238224, 130279701556), (618, 113, 39502037457, 144833677372, 135017371566),
  (619, 114, 39933418455, 145265062069, 135448756263), (640, 115, 40366087805, 150988612809, 140850460911),
  (641, 116, 40799812205, 151422341549, 141284189651), (660, 120, 42538646808, 157102810630, 146642812640),
  (661, 121, 42974432807, 157538601525, 147078603535), (682, 123, 43848816890, 164067530257, 153285686175),
  (683, 124, 44286799811, 164505518658, 153723674576), (708, 126, 45165292507, 171840826065, 160737135891),
  (709, 127, 45605782330, 172281322027, 161177631853), (736, 130, 46932107627, 180318975238, 168732515926),
  (737, 130, 46932107627, 180762070901, 169014688543), (762, 135, 49153486932, 188692588326, 176623359876),
  (763, 135, 49153486932, 189007424192, 176938195742), (793, 138, 50493209789, 198360527212, 185808529624),
  (794, 138, 50493209789, 198762106426, 186210108838), (823, 143, 52741228283, 208152930469, 195279086789),
  (824, 143, 52741228283, 208463966229, 195590122549), (856, 147, 54547713547, 218501362149, 204983826285),
  (857, 148, 55000924417, 218954582385, 205437046521), (887, 154, 57728529632, 228735524373, 214735219371),
  (888, 154, 57728529632, 228977850408, 214977545406), (925, 157, 59100754186, 240948605721, 226304608535),
  (926, 157, 59100754186, 241360506942, 226716509756), (964, 162, 61398309550, 253924256723, 238797490399),
  (965, 162, 61398309550, 254277433691, 239150667367)
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem pChunk_0 : walkPrimeChunk lloFast lhiFast 1 1000 (0, 0, 0, 0) pCk_0 = (true, (168, 64171957028, 265495977870, 249725519362), []) := rfl

private def pCk_1 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [
  (1003, 168, 64171957028, 266636280247, 250704898693), (1004, 168, 64171957028, 267007093111, 251075711557),
  (1043, 175, 67427854669, 279850905236, 263436754544), (1044, 175, 67427854669, 280076885985, 263662735293),
  (1086, 180, 69764810869, 294261062457, 277203219581), (1087, 181, 70233980204, 294730233003, 277672390127),
  (1128, 188, 73525733753, 308395359677, 290532901571), (1129, 189, 73997446861, 308867074738, 291004616632),
  (1180, 193, 75891447385, 326264294625, 307597221289), (1181, 194, 76366181925, 326739031981, 308071958645),
  (1231, 202, 80177812445, 344010447033, 324538758467), (1232, 202, 80177812445, 344171370079, 324538758467),
  (1289, 209, 83534133567, 363970729095, 343533502253), (1290, 209, 83534133567, 364223141776, 343785914934),
  (1351, 217, 87386917459, 385684500620, 364120812456), (1352, 217, 87386917459, 386028771192, 364465083028),
  (1423, 224, 90785715464, 411226975153, 388536825667), (1424, 224, 90785715464, 411528205555, 388838056069),
  (1491, 237, 97140734666, 435378963792, 411562352984), (1492, 237, 97140734666, 435776357704, 411959746896),
  (1566, 246, 101569237245, 462458316504, 437515244374), (1567, 247, 102062947745, 462952034863, 438008962733),
  (1643, 259, 108006876402, 490658759327, 464428302829), (1644, 259, 108006876402, 490988934350, 464758477852),
  (1731, 269, 112994544120, 522545876305, 494867112393), (1732, 269, 112994544120, 522953281396, 495274517484),
  (1824, 281, 119019483088, 557177672599, 528050601273), (1825, 281, 119019483088, 557465601768, 528338530442),
  (1925, 293, 125089011806, 594796805216, 564060503430), (1926, 293, 125089011806, 595110398133, 564374096347)
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem pChunk_1 : walkPrimeChunk lloFast lhiFast 1001 1000 (168, 64171957028, 265495977870, 249725519362) pCk_1 = (true, (303, 130179364224, 623106752184, 591243989076), []) := rfl

private def pCk_2 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [
  (2029, 308, 132732676455, 634297667974, 601952135728), (2030, 308, 132732676455, 634523648723, 602178116477),
  (2140, 322, 139915517336, 676391385516, 642275699764), (2141, 323, 140430145311, 676906077088, 642790391336),
  (2184, 327, 142490900300, 693253394259, 658333093277), (2185, 327, 142490900300, 693661416758, 658741115776),
  (2186, 327, 142490900300, 694130956766, 659210655784), (2187, 327, 142490900300, 694130956766, 659210655784),
  (2188, 327, 142490900300, 694554041835, 659633740853), (2190, 327, 142490900300, 695358125795, 660276901767),
  (2191, 327, 142490900300, 695743748923, 660662524895), (2192, 327, 142490900300, 696073923946, 660992699918),
  (2193, 327, 142490900300, 696516470977, 661435246949), (2194, 327, 142490900300, 696986256169, 661905032141),
  (2195, 327, 142490900300, 697394584906, 662313360878), (2196, 327, 142490900300, 697670466746, 662589242718),
  (2197, 327, 142490900300, 698186872604, 663105648576), (2198, 327, 142490900300, 698526193504, 663444969476),
  (2199, 327, 142490900300, 698968923816, 663887699788), (2200, 327, 142490900300, 699129846862, 663887699788),
  (2201, 327, 142490900300, 699646368386, 664404221312), (2202, 327, 142490900300, 700042673883, 664800526809),
  (2203, 328, 143007444638, 700559280619, 665317133545), (2204, 328, 143007444638, 700982861013, 665740713939),
  (2206, 328, 143007444638, 701453012307, 666210865233), (2207, 329, 143524110752, 701969740745, 666727593671),
  (2208, 329, 143524110752, 702180163599, 666938016525), (2209, 329, 143524110752, 702696928827, 667454781753),
  (2212, 329, 143524110752, 703795524854, 668392454734), (2213, 330, 144040959119, 704312435432, 668909365312),
  (2214, 330, 144040959119, 704561651421, 669158581301), (2215, 330, 144040959119, 704970588934, 669567518814),
  (2216, 330, 144040959119, 705348011158, 669944941038), (2217, 330, 144040959119, 705791288627, 670388218507),
  (2218, 330, 144040959119, 706261804038, 670858733918), (2219, 330, 144040959119, 706648279468, 671245209348),
  (2220, 330, 144040959119, 706890605503, 671487535383), (2221, 331, 144558049721, 707407758169, 672004688049),
  (2222, 331, 144558049721, 707878400908, 672314407742), (2223, 331, 144558049721, 708248135839, 672684142673),
  (2224, 331, 144558049721, 708579283614, 673015290448), (2226, 331, 144558049721, 709146960400, 673582967234),
  (2227, 331, 144558049721, 709664263949, 674100270783), (2228, 331, 144558049721, 710088564971, 674524571805),
  (2229, 331, 144558049721, 710532204748, 674968211582), (2231, 331, 144558049721, 711412509291, 675848516125),
  (2232, 331, 144558049721, 711642966169, 676078973003), (2235, 331, 144558049721, 712836678464, 677111762252),
  (2236, 331, 144558049721, 713261226431, 677536310219), (2237, 332, 145075622186, 713778860668, 678053944456),
  (2238, 332, 145075622186, 714176254580, 678451338368), (2239, 333, 145593254642, 714693948772, 678969032560),
  (2241, 333, 145593254642, 714990494640, 679265578428), (2242, 333, 145593254642, 715461738682, 679736822470),
  (2243, 334, 146111006918, 715979552621, 680254636409), (2244, 334, 146111006918, 716330610017, 680444770759),
  (2245, 334, 146111006918, 716740450463, 680854611205), (2246, 334, 146111006918, 717211807875, 681325968617),
  (2248, 334, 146111006918, 717903785306, 682017946048), (2249, 334, 146111006918, 718421755001, 682535915743),
  (2250, 334, 146111006918, 718421755001, 682535915743), (2251, 335, 146628998193, 718939807796, 683053968538),
  (2253, 335, 146628998193, 719809186531, 683923347273), (2254, 335, 146628998193, 720019609385, 684133770127),
  (2256, 335, 146628998193, 720688131034, 684641368730), (2257, 335, 146628998193, 721206338909, 685159576605),
  (2259, 335, 146628998193, 722048866834, 686002104530), (2260, 335, 146628998193, 722366121595, 686319359291),
  (2264, 335, 146628998193, 724049218207, 688002455903), (2265, 335, 146628998193, 724385923783, 688339161479),
  (2266, 335, 146628998193, 724857882589, 688650197239), (2267, 336, 147147464929, 725376410561, 689168725211),
  (2268, 336, 147147464929, 725376410561, 689168725211), (2269, 337, 147665990861, 725894997694, 689687312344),
  (2272, 337, 147665990861, 726990022418, 690782337068), (2273, 338, 148184635029, 727508727717, 691301042367),
  (2275, 338, 148184635029, 728079327962, 691871642612), (2276, 338, 148184635029, 728505059627, 692297374277),
  (2279, 338, 148184635029, 729867571559, 693498963163), (2280, 338, 148184635029, 730065171204, 693696562808),
  (2281, 339, 148703515047, 730584112214, 694215503818), (2282, 339, 148703515047, 730925950333, 694557341937),
  (2285, 339, 148703515047, 732208189661, 695839581265), (2286, 339, 148703515047, 732533283642, 696164675246),
  (2287, 340, 149222571410, 733052400893, 696683792497), (2290, 340, 149222571410, 734064951245, 697535419803),
  (2291, 340, 149222571410, 734584162722, 698054631280), (2292, 340, 149222571410, 734936640544, 698407109102),
  (2293, 341, 149741803655, 735455933574, 698926402132), (2295, 341, 149741803655, 736118850837, 699589319395),
  (2296, 341, 149741803655, 736368066826, 699838535384), (2297, 342, 150261152900, 736887476787, 700357945345),
  (2298, 342, 150261152900, 737286646398, 700757114956), (2299, 342, 150261152900, 737806092135, 700954714601),
  (2300, 342, 150261152900, 738016514989, 701165137455), (2301, 342, 150261152900, 738462294672, 701610917138),
  (2304, 342, 150261152900, 739193687655, 702342310121), (2305, 342, 150261152900, 739605298325, 702753920791),
  (2308, 342, 150261152900, 740951042262, 704099664728), (2309, 343, 150780851925, 741470801800, 704619424266),
  (2310, 343, 150780851925, 741631724846, 704619424266), (2311, 344, 151300609070, 742151542470, 705139241890),
  (2313, 344, 151300609070, 742904203411, 705891902831), (2314, 344, 151300609070, 743377569099, 706365268519),
  (2316, 344, 151300609070, 744142647288, 707130346708), (2317, 344, 151300609070, 744532023327, 707519722747),
  (2320, 344, 151300609070, 745677782051, 708665481471), (2321, 344, 151300609070, 746197866779, 709024643153),
  (2325, 344, 151300609070, 747497424753, 710324201127), (2326, 344, 151300609070, 747971131259, 710797907633),
  (2331, 344, 151300609070, 749926850579, 712753626953), (2332, 344, 151300609070, 750354220009, 713020073337),
  (2336, 345, 151821002233, 751975293939, 714641147267), (2337, 345, 151821002233, 752422109573, 715087962901),
  (2340, 346, 152341567814, 753458335751, 716124189079), (2341, 347, 152862190769, 753979018687, 716644872015),
  (2345, 347, 152862190769, 755563536884, 718068467166), (2346, 347, 152862190769, 755964094088, 718469024370),
  (2348, 348, 153382985554, 756912770783, 719417701065), (2349, 348, 153382985554, 757138751532, 719643681814),
  (2352, 349, 153903894647, 757918103057, 720423033339), (2353, 349, 153903894647, 758439106829, 720944037111),
  (2356, 349, 153903894647, 759681000215, 722025007451), (2357, 350, 154424974842, 760202140132, 722546147368),
  (2360, 350, 154424974842, 761193535508, 723537542744), (2361, 350, 154424974842, 761641036703, 723985043939),
  (2365, 350, 154424974842, 763404945696, 725588029886), (2366, 350, 154424974842, 763749216268, 725932300458),
  (2370, 350, 154424974842, 765180172854, 727363257044), (2371, 351, 154946452573, 765701710083, 727884794273),
  (2376, 351, 154946452573, 767281069604, 729303230748), (2377, 352, 155468099966, 767802776399, 729824937543),
  (2380, 352, 155468099966, 768916124613, 730938285757), (2381, 353, 155989860227, 769437944212, 731460105356),
  (2383, 354, 156511676850, 770361399355, 732383560499), (2384, 354, 156511676850, 770697210007, 732719371151),
  (2388, 354, 156511676850, 772185683951, 734046922049), (2389, 355, 157033662276, 772707728590, 734568966688),
  (2390, 355, 157033662276, 773075253431, 734936491529), (2392, 355, 157033662276, 773906160219, 735767398317),
  (2393, 356, 157555760002, 774428317094, 736289555192), (2395, 356, 157555760002, 775040098164, 736901336262),
  (2396, 356, 157555760002, 775469278450, 737330516548), (2398, 356, 157555760002, 776393554326, 738093869378),
  (2399, 357, 158078025827, 776915879207, 738616194259), (2402, 357, 158078025827, 777391743678, 739092058730),
  (2403, 357, 158078025827, 777692974080, 739393289132), (2407, 357, 158078025827, 779461618108, 741161933160),
  (2408, 357, 158078025827, 779714030789, 741414345841), (2410, 357, 158078025827, 780530967157, 742070359163),
  (2411, 358, 158600626592, 781053626795, 742593018801), (2415, 358, 158600626592, 782545114888, 744084506894),
  (2416, 358, 158600626592, 782881820464, 744421212470), (2419, 359, 159123394203, 784330099405, 745869491411),
  (2420, 359, 159123394203, 784651945497, 745869491411), (2422, 359, 159123394203, 785373235138, 746590781052),
  (2423, 360, 159646328245, 785896227870, 747113773784), (2426, 360, 159646328245, 786989486841, 748207032755),
  (2427, 360, 159646328245, 787438838505, 748656384419), (2432, 360, 159646328245, 788982246020, 750038868888),
  (2433, 360, 159646328245, 789431763406, 750488386274), (2436, 360, 159646328245, 790549790008, 751606412876),
  (2437, 361, 160169649030, 791073169271, 752129792139), (2441, 362, 160693079904, 792725362053, 753781984921),
  (2442, 362, 160693079904, 793128611134, 754024310956), (2446, 362, 160693079904, 794770980139, 755666679961),
  (2447, 363, 161216675574, 795294634139, 756190333961), (2452, 363, 161216675574, 796889199363, 757784899185),
  (2453, 363, 161216675574, 797412996587, 758147773363), (2458, 363, 161216675574, 799266287224, 760001064000),
  (2459, 364, 161740599628, 799790269431, 760525046207), (2466, 364, 161740599628, 802398574705, 762972428435),
  (2467, 365, 162264741715, 802922774829, 763496628559), (2472, 365, 162264741715, 804878911266, 765452764996),
  (2473, 366, 162789046864, 805403274365, 765977128095), (2477, 367, 163313460501, 806997900416, 767410831100),
  (2478, 367, 163313460501, 807271544813, 767684475497), (2483, 367, 163313460501, 809480005603, 769892936287),
  (2484, 367, 163313460501, 809690428457, 770103359141), (2491, 367, 163313460501, 812636998255, 772889005893),
  (2492, 367, 163313460501, 812938228657, 773190236295), (2502, 367, 163313460501, 816432971628, 776524056220),
  (2503, 368, 163838575065, 816958143714, 777049228306), (2514, 368, 163838575065, 821185064607, 781115226153),
  (2515, 368, 163838575065, 821602527355, 781532688901), (2525, 369, 164364170631, 825690542670, 785459781170),
  (2526, 369, 164364170631, 826096061437, 785865299937), (2530, 369, 164364170631, 827534221869, 787142537323),
  (2531, 370, 164890031938, 828060140309, 787668455763), (2537, 370, 164890031938, 830550918559, 790159234013),
  (2538, 370, 164890031938, 830809301173, 790417616627), (2548, 372, 165942283900, 834703753146, 793990222508),
  (2549, 373, 166468620908, 835230147042, 794516616404), (2556, 374, 166995010564, 837840357185, 796965903501),
  (2557, 375, 167521557916, 838366961318, 797492507634), (2569, 375, 167521557916, 842977631826, 801942255096),
  (2570, 375, 167521557916, 843350024067, 802314647337), (2582, 376, 168048680338, 848340206397, 807143906621),
  (2583, 376, 168048680338, 848589422386, 807393122610), (2594, 378, 169103600194, 852997350334, 811640127512),
  (2595, 378, 169103600194, 853343184743, 811985961921), (2608, 378, 169103600194, 858468293237, 816789224323),
  (2609, 379, 169631498941, 858996248084, 817317179170), (2621, 381, 170687809982, 863767012162, 821927020202),
  (2622, 381, 170687809982, 864175034661, 822335042701), (2637, 382, 171216323389, 870040528226, 828039613220),
  (2638, 382, 171216323389, 870522682957, 828521767951), (2655, 383, 171745192764, 877090356864, 834767595766),
  (2656, 383, 171745192764, 877386902732, 835064141634), (2670, 386, 173332762143, 883258204451, 840452674215),
  (2671, 387, 173862237390, 883787735026, 840982204790), (2676, 387, 173862237390, 885321068287, 842354615005),
  (2677, 388, 174391863255, 885850749408, 842884296126), (2685, 389, 174921639399, 889121814538, 845994438210),
  (2686, 389, 174921639399, 889605179616, 846477803288), (2698, 392, 176511467495, 894291632030, 851003332656),
  (2699, 393, 177041642748, 894821862276, 851533562902), (2711, 395, 178102489703, 899465347548, 856016125128),
  (2712, 395, 178102489703, 899782602309, 856333379889), (2723, 397, 179163683063, 904382843996, 860772698530),
  (2724, 397, 179163683063, 904746911400, 861136765934), (2735, 399, 180225566727, 909284287195, 865513218683),
  (2736, 399, 180225566727, 909481886840, 865710818328), (2748, 400, 180756778487, 914285103437, 870353111879),
  (2749, 401, 181288185873, 914816565238, 870884573680), (2763, 402, 181819690859, 920096795757, 875842958107),
  (2764, 402, 181819690859, 920535565743, 876281728093), (2776, 403, 182351536333, 925299085197, 880884324501),
  (2777, 404, 182883623958, 925831226923, 881416466227), (2790, 405, 183416001015, 930971274431, 886234667643),
  (2791, 406, 183948426189, 931503753553, 886767146765), (2802, 408, 185013660757, 935719787369, 890822257535),
  (2803, 409, 185546373916, 936252554345, 891355024511), (2818, 409, 185546373916, 942187763362, 896968387436),
  (2819, 410, 186079469140, 942720912231, 897501536305), (2823, 410, 186079469140, 944328063264, 899108687338),
  (2824, 410, 186079469140, 944721758310, 899502382384), (2835, 411, 186612896895, 948887375428, 903507076456),
  (2836, 411, 186612896895, 949327871390, 903947572418), (2850, 413, 187680083630, 954882422878, 909180277814),
  (2851, 414, 188213936519, 955416329076, 909714184012), (2865, 416, 189282018439, 961066971680, 915203903570),
  (2866, 416, 189282018439, 961554690221, 915691622111), (2883, 417, 189816527342, 968458503215, 922273589013),
  (2884, 417, 189816527342, 968769538975, 922584624773), (2900, 419, 190886149760, 975107880564, 928762043316),
  (2901, 419, 190886149760, 975569205901, 929223368653), (2916, 421, 191956420618, 981457326780, 934628720394),
  (2917, 422, 192491809678, 981992768483, 935164162097), (2936, 423, 193027428458, 989764698378, 942775168946),
  (2937, 423, 193027428458, 990226851826, 943076399348), (2956, 425, 194099534252, 997710150892, 950398775368),
  (2957, 426, 194635837501, 998246506396, 950935130872), (2973, 429, 196245472198, 1004884504966, 957251283350),
  (2974, 429, 196245472198, 1005374706214, 957741484598), (2983, 429, 196245472198, 1008907427681, 961113283019),
  (2984, 429, 196245472198, 1009304821593, 961510676931), (2997, 429, 196245472198, 1014396131804, 966441064096),
  (2998, 429, 196245472198, 1014886872512, 966931804804)
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem pChunk_2 : walkPrimeChunk lloFast lhiFast 2001 1000 (303, 130179364224, 623106752184, 591243989076) pCk_2 = (true, (430, 196782722124, 1015424174300, 967469106592), []) := rfl

private def pCk_3 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [
  (3018, 432, 197857534768, 1022956594314, 974679680514), (3019, 433, 198395230841, 1023494342067, 975217428267),
  (3040, 435, 199471110875, 1031814220039, 983054537101), (3041, 436, 200009294309, 1032352454956, 983592772018),
  (3063, 438, 201086277530, 1041498445222, 992416916192), (3064, 438, 201086277530, 1041897614833, 992816085803),
  (3087, 441, 202703153534, 1050741309320, 1001337934198), (3088, 441, 202703153534, 1051094486288, 1001691111166),
  (3113, 443, 203782055996, 1061661961055, 1011775816795), (3114, 443, 203782055996, 1062007795464, 1012121651204),
  (3140, 446, 205402135397, 1072250381258, 1022042390906), (3141, 446, 205402135397, 1072643311422, 1022435321070),
  (3162, 446, 205402135397, 1081249455969, 1030558696479), (3163, 447, 205942959047, 1081790330069, 1031099570579),
  (3168, 448, 206483867528, 1083663028650, 1032811346114), (3169, 449, 207024818384, 1084204029908, 1033352347372),
  (3197, 452, 208648769176, 1095829769955, 1044656241327), (3198, 452, 208648769176, 1096251121230, 1045077592602),
  (3225, 456, 210816232329, 1107188252589, 1055531954823), (3226, 456, 210816232329, 1107683912843, 1056027615077),
  (3256, 459, 212443814569, 1119809939469, 1067670872565), (3257, 460, 212986603906, 1120352778525, 1068213711621),
  (3291, 462, 214072511682, 1134384873256, 1081602114168), (3292, 462, 214072511682, 1134835376471, 1082052617383),
  (3322, 467, 216791651609, 1147270273447, 1094004745221), (3323, 468, 217335787491, 1147814458567, 1094548930341),
  (3353, 472, 219513499295, 1159934029716, 1106346655398), (3354, 472, 219513499295, 1160358577683, 1106771203365),
  (3385, 476, 221693494285, 1173130586083, 1119060442627), (3386, 476, 221693494285, 1173629495236, 1119559351780),
  (3417, 480, 223876186827, 1186443202452, 1131729366812), (3418, 480, 223876186827, 1186942742930, 1132228907290),
  (3456, 482, 224969142443, 1202331530980, 1146974003156), (3457, 483, 225515931805, 1202878368673, 1147520840849),
  (3490, 487, 227703709729, 1216618549678, 1160778252716), (3491, 488, 228251156000, 1217166044065, 1161325747103),
  (3526, 491, 229894529919, 1231725353597, 1175241364451), (3527, 492, 230442664799, 1232273536370, 1175789547224),
  (3558, 498, 233733068101, 1245114911671, 1188148153387), (3559, 499, 234281809199, 1245663700470, 1188696942186),
  (3593, 503, 236478502407, 1259590829799, 1202141302377), (3594, 503, 236478502407, 1260020010085, 1202570482663),
  (3630, 507, 238677657988, 1275005308397, 1216751165745), (3631, 508, 239227743385, 1275555441078, 1217301298426),
  (3669, 511, 240878847444, 1291463463835, 1232726552045), (3670, 511, 240878847444, 1291859769332, 1233122857542),
  (3704, 517, 244185302780, 1306116451128, 1246896770200), (3705, 517, 244185302780, 1306486186059, 1247266505131),
  (3740, 522, 246944341827, 1321223498096, 1261360124984), (3741, 522, 246944341827, 1321701891526, 1261838518414),
  (3780, 526, 249154697569, 1337525941665, 1277018876369), (3781, 526, 249154697569, 1338078773055, 1277571707759),
  (3821, 530, 251367498970, 1355413127284, 1294262369804), (3822, 530, 251367498970, 1355585262570, 1294434505090),
  (3862, 535, 254136827975, 1372580628359, 1310786178695), (3863, 536, 254691070424, 1373134916891, 1311340467227),
  (3906, 539, 256354802819, 1390855208585, 1328256143691), (3907, 540, 256909805428, 1391410257072, 1328811192178),
  (3945, 547, 260796947585, 1407636699841, 1344554865809), (3946, 547, 260796947585, 1408145881477, 1345064047445),
  (3990, 550, 262465056052, 1426711868111, 1362986341895), (3991, 550, 262465056052, 1427268327422, 1363542801206)
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem pChunk_3 : walkPrimeChunk lloFast lhiFast 3001 1000 (430, 196782722124, 1015424174300, 967469106592) pCk_3 = (true, (550, 262465056052, 1430787756627, 1366579461273), []) := rfl

private def pCk_4 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [
  (4031, 557, 266362649946, 1444400484342, 1379709419850), (4032, 557, 266362649946, 1444400484342, 1379709419850),
  (4077, 561, 268592807078, 1463784101685, 1398449345009), (4078, 561, 268592807078, 1464295491760, 1398960735084),
  (4125, 566, 271383504687, 1483915378297, 1417615083345), (4126, 566, 271383504687, 1484427580152, 1418127285200),
  (4170, 573, 275295956731, 1503169400719, 1436225413583), (4171, 573, 275295956731, 1503728820911, 1436784833775),
  (4219, 578, 278095601361, 1524457992150, 1456870312830), (4220, 578, 278095601361, 1524817153832, 1457229474512),
  (4266, 585, 282019578911, 1544307371336, 1475915076786), (4267, 585, 282019578911, 1544868318550, 1476476024000),
  (4316, 590, 284825362126, 1566058275667, 1496861365887), (4317, 590, 284825362126, 1566546274646, 1497349364866),
  (4365, 596, 288198139957, 1587091527804, 1517090002794), (4366, 596, 288198139957, 1587607498236, 1517605973226),
  (4420, 600, 290449587952, 1610438964961, 1539632824721), (4421, 601, 291012891942, 1611002331201, 1540196190961),
  (4474, 607, 294394954686, 1633915441196, 1562304685726), (4475, 607, 294394954686, 1634263563928, 1562652808458),
  (4526, 615, 298911310452, 1656417663791, 1583841370045), (4527, 615, 298911310452, 1656835126539, 1584258832793),
  (4583, 620, 301738231961, 1681319233013, 1607938324037), (4584, 620, 301738231961, 1681671710835, 1608290801859),
  (4641, 626, 305135229744, 1706135512714, 1631789065462), (4642, 626, 305135229744, 1706655597442, 1632148227144),
  (4697, 634, 309670157313, 1730879283153, 1655567297625), (4698, 634, 309670157313, 1731105263902, 1655793278374),
  (4757, 640, 313076815289, 1756838360100, 1680560836296), (4758, 640, 313076815289, 1757286377226, 1681008853422),
  (4815, 648, 317626229555, 1782055385122, 1704973246088), (4816, 648, 317626229555, 1782307797803, 1705225658769),
  (4881, 653, 320473865084, 1810728632410, 1732520032054), (4882, 653, 320473865084, 1811252121703, 1733043521347),
  (4943, 661, 325037657610, 1838245652948, 1759071514316), (4944, 661, 325037657610, 1838556688708, 1759382550076)
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem pChunk_4 : walkPrimeChunk lloFast lhiFast 4001 1000 (550, 262465056052, 1430787756627, 1366579461273) pCk_4 = (true, (669, 329607312119, 1862881051458, 1782741374550), []) := rfl

private def pCk_5 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [
  (5004, 670, 330178889343, 1864806802250, 1784667125342), (5005, 670, 330178889343, 1865139860582, 1784839260628),
  (5068, 677, 334182549995, 1893146951016, 1812041735832), (5069, 677, 334182549995, 1893719452074, 1812614236890),
  (5132, 685, 338765374626, 1921048761347, 1838817084841), (5133, 685, 338765374626, 1921548386493, 1839316709987),
  (5199, 692, 342782090885, 1950894710462, 1867697495680), (5200, 692, 342782090885, 1951066845748, 1867869630966),
  (5271, 698, 346229761278, 1982648805881, 1898164206731), (5272, 698, 346229761278, 1983084393388, 1898599794238),
  (5342, 706, 350833451243, 2014423150945, 1928651167427), (5343, 706, 350833451243, 2014925461254, 1929153477736),
  (5415, 714, 355445634169, 2046774545001, 1959876100161), (5416, 714, 355445634169, 2047211941182, 1960313496342),
  (5482, 724, 361218536513, 2076669753132, 1988644846970), (5483, 725, 361796264592, 2077247535717, 1989222629555),
  (5556, 732, 365843192407, 2109611879521, 2020460512037), (5557, 733, 366421844676, 2110190585871, 2021039218387),
  (5636, 739, 369895587398, 2145037575988, 2054598824136), (5637, 739, 369895587398, 2145543481271, 2055104729419),
  (5706, 751, 376854816070, 2176550911397, 2084985698223), (5707, 751, 376854816070, 2177131375420, 2085566162246),
  (5782, 758, 380920495090, 2210733053654, 2118041379158), (5783, 759, 381501799504, 2211314410969, 2118622736473),
  (5856, 769, 387319697888, 2243982736701, 2150003677837), (5857, 770, 387901878835, 2244564970172, 2150585911308),
  (5930, 779, 393144748457, 2277297054814, 2182030611582), (5931, 779, 393144748457, 2277732642321, 2182466199089)
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem pChunk_5 : walkPrimeChunk lloFast lhiFast 5001 1000 (669, 329607312119, 1862881051458, 1782741374550) pCk_5 = (true, (783, 395478330674, 2308846533186, 2212614551678), []) := rfl

private def pCk_6 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [
  (6012, 785, 396646086786, 2314599148007, 2218206243453), (6013, 785, 396646086786, 2315052524693, 2218659620139),
  (6090, 794, 401905948635, 2349751567682, 2252071278760), (6091, 795, 402490736620, 2350336407115, 2252656118193),
  (6172, 803, 407172728723, 2387114155361, 2287985559025), (6173, 804, 407758436206, 2387699913926, 2288571317590),
  (6256, 812, 412447691667, 2424798419175, 2324543361517), (6257, 813, 413034306219, 2425385084455, 2325130026797),
  (6335, 824, 419491424847, 2460931377680, 2359388935654), (6336, 824, 419491424847, 2461092300726, 2359388935654),
  (6415, 834, 425369052545, 2497472596916, 2394481847476), (6416, 834, 425369052545, 2497874848992, 2394884099552),
  (6500, 842, 430078858008, 2536215848035, 2432098637273), (6501, 842, 430078858008, 2536731324866, 2432453191058),
  (6584, 852, 435976266587, 2574555394650, 2468989876474), (6585, 852, 435976266587, 2574963723387, 2469398205211),
  (6674, 860, 440700873659, 2615769920395, 2508595171759), (6675, 860, 440700873659, 2616071150797, 2508896402161),
  (6762, 870, 446614063906, 2656126999991, 2547664866987), (6763, 871, 447205877529, 2656718862448, 2548256729444),
  (6851, 881, 453128757893, 2697383220987, 2587472780569), (6852, 881, 453128757893, 2697809188156, 2587898747738),
  (6944, 890, 458466054824, 2740034604004, 2628514933126), (6945, 890, 458466054824, 2740446505225, 2628926834347)
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem pChunk_6 : walkPrimeChunk lloFast lhiFast 6001 1000 (783, 395478330674, 2308846533186, 2212614551678) pCk_6 = (true, (900, 464404524349, 2765813600476, 2653489314368), []) := rfl

private def pCk_7 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [
  (7029, 904, 466781640464, 2779385856115, 2666417877823), (7030, 904, 466781640464, 2779825781795, 2666857803503),
  (7122, 912, 471540631297, 2822611945355, 2708356582695), (7123, 912, 471540631297, 2823207278866, 2708951916206),
  (7216, 922, 477498571384, 2865825272530, 2749960679410), (7217, 922, 477498571384, 2866290892997, 2750426299877),
  (7311, 932, 483464619033, 2909933529287, 2792620628753), (7312, 932, 483464619033, 2910344555056, 2793031654522),
  (7413, 940, 488244443704, 2957579556410, 2838657425416), (7414, 940, 488244443704, 2958131061236, 2839048007196),
  (7514, 951, 494827799744, 3004770616428, 2884078331928), (7515, 951, 494827799744, 3005114081726, 2884421797226),
  (7606, 966, 503817148539, 3047638022907, 2925658354039), (7607, 967, 504416856650, 3048237777393, 2926258108525),
  (7702, 977, 510419138202, 3092474920821, 2968886021493), (7703, 978, 511019688150, 3093075516911, 2969486617583),
  (7803, 987, 516428491114, 3139996352729, 3014798222941), (7804, 987, 516428491114, 3140504781771, 3015306651983),
  (7905, 998, 523049409152, 3187780831264, 3060973471016), (7906, 998, 523049409152, 3188336648278, 3061529288030)
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem pChunk_7 : walkPrimeChunk lloFast lhiFast 7001 1000 (900, 464404524349, 2765813600476, 2653489314368) pCk_7 = (true, (1007, 528472891450, 3232585927075, 3104008413321), []) := rfl

private def pCk_8 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [
  (8009, 1008, 529076073135, 3237024797446, 3108286360646), (8010, 1008, 529076073135, 3237326027848, 3108587591048),
  (8112, 1020, 536320024954, 3285563948587, 3155216281327), (8113, 1020, 536320024954, 3286037430072, 3155689762812),
  (8220, 1030, 542364959302, 3336359061597, 3204402163877), (8221, 1031, 542969867745, 3336964035436, 3205007137716),
  (8324, 1044, 550839208229, 3385623520880, 3252057392700), (8325, 1044, 550839208229, 3385865846915, 3252299718735),
  (8431, 1055, 557508200287, 3436389393387, 3301053111701), (8432, 1055, 557508200287, 3436809984615, 3301473702929),
  (8542, 1065, 563579448638, 3489171924266, 3352065489074), (8543, 1066, 564186920859, 3489779460207, 3352673025015),
  (8655, 1077, 570874937042, 3542995040581, 3404118451883), (8656, 1077, 570874937042, 3543417385361, 3404540796663),
  (8760, 1092, 580006692956, 3592632830019, 3451986087815), (8761, 1093, 580615903269, 3593242102959, 3452595360755),
  (8866, 1105, 587931858738, 3643568872707, 3501151976997), (8867, 1106, 588541860969, 3644178937078, 3501762041368),
  (8979, 1116, 594647007627, 3697649892662, 3553462843446), (8980, 1116, 594647007627, 3698059733108, 3553872683892)
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem pChunk_8 : walkPrimeChunk lloFast lhiFast 8001 1000 (1007, 528472891450, 3232585927075, 3104008413321) pCk_8 = (true, (1117, 595257971869, 3707350387932, 3562841492624), []) := rfl

private def pCk_9 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [
  (9091, 1128, 601982029432, 3751328416558, 3605371213836), (9092, 1128, 601982029432, 3751847121857, 3605889919135),
  (9202, 1140, 609327327997, 3804847680604, 3657120324376), (9203, 1141, 609939826676, 3805460239933, 3657732883705),
  (9318, 1152, 616681671168, 3860270770346, 3710451414520), (9319, 1153, 617294981777, 3860884141136, 3711064785310),
  (9430, 1166, 625273588152, 3914169768460, 3762741182174), (9431, 1167, 625887700985, 3914783941017, 3763355354731),
  (9538, 1180, 633875708034, 3966341640276, 3813142900484), (9539, 1181, 634490613609, 3966956605127, 3813757865335),
  (9651, 1192, 641259843104, 4020810976455, 3865842083157), (9652, 1192, 641259843104, 4021333670081, 3866364776783),
  (9766, 1203, 648036801915, 4076384290872, 3919645244068), (9767, 1204, 648653265427, 4077000812805, 3920261766001),
  (9876, 1218, 657289288556, 4129900780506, 3971391580196), (9877, 1218, 657289288556, 4130387460724, 3971878260414),
  (9992, 1229, 664082548327, 4186229611264, 4025789334402), (9993, 1229, 664082548327, 4186773957723, 4026333680861)
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem pChunk_9 : walkPrimeChunk lloFast lhiFast 9001 1000 (1117, 595257971869, 3707350387932, 3562841492624) pCk_9 = (true, (1229, 664082548327, 4189706000656, 4029104800748), []) := rfl

private def pCk_10 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [
  (10108, 1241, 671504323441, 4242704717262, 4080494286894), (10109, 1241, 671504323441, 4243323548556, 4080952195142),
  (10224, 1254, 679553487310, 4299292729425, 4135151222505), (10225, 1254, 679553487310, 4299696307317, 4135554800397),
  (10336, 1268, 688232943194, 4353737939016, 4187826278590), (10337, 1269, 688853254241, 4354358306474, 4188446646048),
  (10456, 1278, 694439519546, 4412385512377, 4244542775399), (10457, 1279, 695060605125, 4413006653981, 4245163917003),
  (10578, 1290, 701895872049, 4472256930548, 4302483117018), (10579, 1290, 701895872049, 4472878805846, 4303104992316),
  (10697, 1304, 710606797090, 4530410410101, 4358544596973), (10698, 1304, 710606797090, 4530912795604, 4359046982476),
  (10823, 1315, 717458840775, 4592593131039, 4418796241359), (10824, 1315, 717458840775, 4593003270074, 4419045457348),
  (10947, 1329, 726190931453, 4653350397871, 4477461508593), (10948, 1329, 726190931453, 4653750955075, 4477862065797)
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem pChunk_10 : walkPrimeChunk lloFast lhiFast 10001 1000 (1229, 664082548327, 4189706000656, 4029104800748) pCk_10 = (true, (1335, 729936740060, 4679252552988, 4502559048480), []) := rfl

private def pCk_11 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [
  (11075, 1342, 734310011761, 4716202705104, 4538382739274), (11076, 1342, 734310011761, 4716660905036, 4538840939206),
  (11204, 1356, 743064201046, 4780193871624, 4600281906196), (11205, 1356, 743064201046, 4780490417492, 4600578452064),
  (11335, 1370, 751830081997, 4844655094604, 4662651129578), (11336, 1370, 751830081997, 4845142065756, 4663138100730),
  (11471, 1383, 759980106684, 4912232375659, 4728136411035), (11472, 1383, 759980106684, 4912599900500, 4728503935876),
  (11611, 1396, 768139632052, 4981713921799, 4795365034531), (11612, 1396, 768139632052, 4982249040714, 4795900153446),
  (11756, 1409, 776310305196, 5053465913558, 4864703180600), (11757, 1409, 776310305196, 5054021167820, 4865258434862),
  (11900, 1425, 786379447341, 5125106221342, 4934090565740), (11901, 1425, 786379447341, 5125662292454, 4934646636852)
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem pChunk_11 : walkPrimeChunk lloFast lhiFast 11001 1000 (1335, 729936740060, 4679252552988, 4502559048480) pCk_11 = (true, (1438, 794569440148, 5174744519046, 4981958709938), []) := rfl

private def pCk_12 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [
  (12042, 1442, 797091196107, 5195574560950, 5002145059658), (12043, 1443, 797721746715, 5196205163312, 5002775662020),
  (12191, 1457, 806555008120, 5270335135945, 5074491788963), (12192, 1457, 806555008120, 5270660229926, 5074816882944),
  (12340, 1473, 816662902406, 5344605299830, 5146509030204), (12341, 1473, 816662902406, 5345106928500, 5147010658874),
  (12489, 1490, 827416988387, 5419168740188, 5218497701826), (12490, 1490, 827416988387, 5419647234934, 5218976196572),
  (12637, 1509, 839450878405, 5493139774984, 5290215813978), (12638, 1509, 839450878405, 5493727070032, 5290803109026),
  (12796, 1525, 849597526008, 5573162015349, 5367663285607), (12797, 1525, 849597526008, 5573796665788, 5368297936046),
  (12958, 1542, 860393267132, 5654774894268, 5446540472744), (12959, 1543, 861028717130, 5655410394123, 5447175972599)
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem pChunk_12 : walkPrimeChunk lloFast lhiFast 12001 1000 (1438, 794569440148, 5174744519046, 4981958709938) pCk_12 = (true, (1547, 863570889839, 5675591404788, 5466874214126), []) := rfl

private def pCk_13 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [
  (13126, 1561, 872474369181, 5738779708176, 5527970517916), (13127, 1562, 873110683942, 5739416072480, 5528606882220),
  (13304, 1579, 883935733934, 5829100504739, 5615555622697), (13305, 1579, 883935733934, 5829556034280, 5616011152238),
  (13486, 1598, 896051784234, 5921036320933, 5704272977971), (13487, 1599, 896689915359, 5921674500962, 5704911158000),
  (13685, 1616, 907547612943, 6021986766979, 5802004963097), (13686, 1616, 907547612943, 6022505707989, 5802523904107),
  (13882, 1640, 922896865236, 6121629864256, 5898590522500), (13883, 1641, 923536958508, 6122270005772, 5899230664016)
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem pChunk_13 : walkPrimeChunk lloFast lhiFast 13001 1000 (1547, 863570889839, 5675591404788, 5466874214126) pCk_13 = (true, (1652, 930580915767, 6181738493610, 5956928998348), []) := rfl

private def pCk_14 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [
  (14094, 1662, 936989920150, 6229614480643, 6003195754921), (14095, 1662, 936989920150, 6230147629512, 6003728903790),
  (14326, 1680, 948540438270, 6348241418343, 6118121462563), (14327, 1681, 949182625629, 6348883653275, 6118763697495),
  (14561, 1707, 965895820242, 6467825031412, 6234003845574), (14562, 1707, 965895820242, 6468274383076, 6234453197238),
  (14806, 1734, 983281269209, 6593189353832, 6355023245752), (14807, 1734, 983281269209, 6593833796085, 6355667688005)
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem pChunk_14 : walkPrimeChunk lloFast lhiFast 14001 1000 (1652, 930580915767, 6181738493610, 5956928998348) pCk_14 = (true, (1754, 996177354414, 6692579419051, 6451516696143), []) := rfl

private def pCk_15 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [
  (15068, 1759, 999404535224, 6727764338200, 6485575153970), (15069, 1759, 999404535224, 6728336240697, 6486147056467),
  (15330, 1791, 1020082628112, 6862275990625, 6615902807199), (15331, 1792, 1020729379927, 6862922788669, 6616549605243),
  (15610, 1820, 1038855314752, 7006728390846, 6755688439086), (15611, 1820, 1038855314752, 7007376381846, 6756336430086),
  (15898, 1852, 1059608808270, 7155234465659, 6899688668611), (15899, 1852, 1059608808270, 7155883683767, 6900337886719)
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem pChunk_15 : walkPrimeChunk lloFast lhiFast 15001 1000 (1754, 996177354414, 6692579419051, 6451516696143) pCk_15 = (true, (1862, 1066102393398, 7207947175705, 6950631225151), []) := rfl

private def pCk_16 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [
  (16201, 1883, 1079752963984, 7312074811208, 7051701322780), (16202, 1883, 1079752963984, 7312678804637, 7052305316209),
  (16524, 1913, 1099286797911, 7479503880061, 7213819931115), (16525, 1913, 1099286797911, 7479939670956, 7214255722010),
  (16867, 1944, 1119511417504, 7658079020749, 7386923688239), (16868, 1944, 1119511417504, 7658639218367, 7387483885857)
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem pChunk_16 : walkPrimeChunk lloFast lhiFast 16001 1000 (1862, 1066102393398, 7207947175705, 6950631225151) pCk_16 = (true, (1960, 1129965819918, 7727360030231, 7454112698123), []) := rfl

private def pCk_17 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [
  (17216, 1983, 1145010309154, 7840150844170, 7563363205050), (17217, 1983, 1145010309154, 7840657953062, 7563870313942),
  (17580, 2021, 1169910913007, 8030345715723, 7747603923901), (17581, 2022, 1170566823221, 8031001688451, 7748259896629),
  (17965, 2059, 1194864914045, 8232686782337, 7943829914767), (17966, 2059, 1194864914045, 8233297687609, 7944440820039)
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem pChunk_17 : walkPrimeChunk lloFast lhiFast 17001 1000 (1960, 1129965819918, 7727360030231, 7454112698123) pCk_17 = (true, (2064, 1198152137681, 8250713398795, 7961373762087), []) := rfl

private def pCk_18 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [
  (18357, 2103, 1223821689980, 8439017541248, 8144045597930), (18358, 2103, 1223821689980, 8439629888888, 8144657945570),
  (18498, 2118, 1233707962466, 8513179504116, 8215954638154)
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem pChunk_18 : walkPrimeChunk lloFast lhiFast 18001 500 (2064, 1198152137681, 8250713398795, 7961373762087) pCk_18 = (true, (2118, 1233707962466, 8514081213966, 8216856348004), []) := rfl

def primeCkSub_0 : KvTree (ℕ × ℕ × ℕ × ℕ) :=
  (.node 345 (68, 20912192289, 67533838688, 62223378170) (.node 326 (66, 20132244639, 62702538749, 57713924323) (.node 321 (66, 20132244639, 61590408495, 56601794069) (.node 318 (66, 20132244639, 60889911783, 56062220403) (.node 11 (5, 519744371, 160923046, 0) (.node 7 (4, 358827346, 0, 0) .nil .nil) .nil) (.node 320 (66, 20132244639, 61276815578, 56288201152) (.node 319 (66, 20132244639, 61276815578, 56288201152) .nil .nil) .nil)) (.node 324 (66, 20132244639, 62188565344, 57199950918) (.node 323 (66, 20132244639, 62188565344, 57199950918) (.node 322 (66, 20132244639, 61800831349, 56812216923) .nil .nil) .nil) (.node 325 (66, 20132244639, 62360700630, 57372086204) .nil .nil))) (.node 334 (67, 20521615754, 64957609504, 59808072032) (.node 330 (66, 20132244639, 63685896264, 58536358792) (.node 329 (66, 20132244639, 63524973218, 58536358792) (.node 327 (66, 20132244639, 63017374615, 58028760189) .nil .nil) .nil) (.node 333 (67, 20521615754, 64614144206, 59464606734) (.node 331 (67, 20521615754, 64075272303, 58925734831) .nil .nil) .nil)) (.node 340 (68, 20912192289, 66482023584, 61332486112) (.node 337 (68, 20912192289, 65630363901, 60480826429) (.node 336 (67, 20521615754, 65239782121, 60090244649) .nil .nil) .nil) (.node 341 (68, 20912192289, 66873403508, 61562942990) .nil .nil)))) (.node 367 (73, 22882462895, 73610070272, 67816840616) (.node 357 (71, 22091344234, 70668955613, 65197572049) (.node 349 (70, 21697655254, 68891128440, 63580667922) (.node 348 (69, 21304730955, 68498198276, 63187737758) (.node 346 (68, 20912192289, 67879673097, 62569212579) .nil .nil) .nil) (.node 353 (71, 22091344234, 69617881818, 64146498254) (.node 352 (70, 21697655254, 69224186772, 63752803208) .nil .nil) .nil)) (.node 362 (72, 22486164141, 72155972388, 66684588824) (.node 361 (72, 22486164141, 71807103902, 66335720338) (.node 358 (71, 22091344234, 71017078345, 65545694781) .nil .nil) .nil) (.node 366 (72, 22486164141, 73213764775, 67420535119) .nil .nil))) (.node 382 (75, 23678307446, 77487524776, 71533372074) (.node 378 (74, 23279849784, 76213888369, 70259735667) (.node 373 (74, 23279849784, 75206332324, 69413102668) (.node 372 (73, 22882462895, 74808938412, 69015708756) .nil .nil) .nil) (.node 379 (75, 23678307446, 76612353328, 70658200626) .nil .nil)) (.node 389 (77, 24477674750, 79360427503, 73245351755) (.node 388 (76, 24077469581, 78960214593, 72845138845) (.node 383 (76, 24077469581, 77886694387, 71932541685) .nil .nil) .nil) (.node 396 (77, 24477674750, 81068996751, 74792997957) .nil .nil)))))

def primeCkSub_1 : KvTree (ℕ × ℕ × ℕ × ℕ) :=
  (.node 499 (95, 31846487347, 109954130008, 102068900754) (.node 445 (86, 28127485871, 94687524976, 87767833998) (.node 419 (81, 26090249169, 87581130781, 80983285895) (.node 409 (80, 25685059001, 84643085977, 78206164137) (.node 403 (79, 25281489697, 83110424212, 76834425418) (.node 402 (79, 25281489697, 82707832048, 76431833254) .nil .nil) .nil) (.node 418 (80, 25685059001, 87175931620, 80578086734) (.node 410 (80, 25685059001, 84892301966, 78455380126) .nil .nil) .nil)) (.node 437 (84, 27310239310, 92515580438, 85756812506) (.node 429 (82, 26495758863, 90269372313, 83510604381) (.node 428 (82, 26495758863, 89936313981, 83338469095) .nil .nil) .nil) (.node 438 (84, 27310239310, 92803509607, 86044741675) .nil .nil))) (.node 476 (91, 30184289961, 103409316873, 96006856757) (.node 457 (88, 28948331510, 98004977728, 90924363704) (.node 456 (87, 28537316175, 97593951959, 90513337935) (.node 446 (86, 28127485871, 95050399154, 88130708176) .nil .nil) .nil) (.node 466 (90, 29771822175, 100576882033, 93335344963) (.node 465 (90, 29771822175, 100211063650, 92969526580) .nil .nil) .nil)) (.node 488 (93, 31013741820, 106770466414, 99046160206) (.node 487 (93, 31013741820, 106494584574, 98770278366) (.node 477 (91, 30184289961, 103675763257, 96273303141) .nil .nil) .nil) (.node 498 (94, 31429572344, 109537203127, 101651973873) .nil .nil)))) (.node 600 (109, 37780677899, 139183834210, 129850297542) (.node 545 (100, 33944417433, 123007680679, 114478759241) (.node 526 (99, 33522073774, 117412646157, 109205570811) (.node 513 (97, 32682184494, 113530222839, 105484070539) (.node 512 (97, 32682184494, 113332623194, 105286470894) .nil .nil) .nil) (.node 544 (100, 33944417433, 122692844813, 114163923375) (.node 527 (99, 33522073774, 117833237385, 109626162039) .nil .nil) .nil)) (.node 580 (106, 36495179681, 133302910097, 124291219521) (.node 563 (103, 35216818744, 128481778886, 119631011356) (.node 562 (102, 34791800491, 128056758730, 119205991200) .nil .nil) .nil) (.node 581 (106, 36495179681, 133599455965, 124587765389) .nil .nil))) (.node 641 (116, 40799812205, 151422341549, 141284189651) (.node 619 (114, 39933418455, 145265062069, 135448756263) (.node 618 (113, 39502037457, 144833677372, 135017371566) (.node 601 (110, 38210078764, 139613238224, 130279701556) .nil .nil) .nil) (.node 640 (115, 40366087805, 150988612809, 140850460911) .nil .nil)) (.node 682 (123, 43848816890, 164067530257, 153285686175) (.node 661 (121, 42974432807, 157538601525, 147078603535) (.node 660 (120, 42538646808, 157102810630, 146642812640) .nil .nil) .nil) (.node 683 (124, 44286799811, 164505518658, 153723674576) .nil .nil)))))

def primeCkSub_2 : KvTree (ℕ × ℕ × ℕ × ℕ) :=
  (.node 1086 (180, 69764810869, 294261062457, 277203219581) (.node 857 (148, 55000924417, 218954582385, 205437046521) (.node 793 (138, 50493209789, 198360527212, 185808529624) (.node 737 (130, 46932107627, 180762070901, 169014688543) (.node 736 (130, 46932107627, 180318975238, 168732515926) (.node 709 (127, 45605782330, 172281322027, 161177631853) .nil .nil) .nil) (.node 763 (135, 49153486932, 189007424192, 176938195742) (.node 762 (135, 49153486932, 188692588326, 176623359876) .nil .nil) .nil)) (.node 824 (143, 52741228283, 208463966229, 195590122549) (.node 823 (143, 52741228283, 208152930469, 195279086789) (.node 794 (138, 50493209789, 198762106426, 186210108838) .nil .nil) .nil) (.node 856 (147, 54547713547, 218501362149, 204983826285) .nil .nil))) (.node 965 (162, 61398309550, 254277433691, 239150667367) (.node 925 (157, 59100754186, 240948605721, 226304608535) (.node 888 (154, 57728529632, 228977850408, 214977545406) (.node 887 (154, 57728529632, 228735524373, 214735219371) .nil .nil) .nil) (.node 964 (162, 61398309550, 253924256723, 238797490399) (.node 926 (157, 59100754186, 241360506942, 226716509756) .nil .nil) .nil)) (.node 1043 (175, 67427854669, 279850905236, 263436754544) (.node 1004 (168, 64171957028, 267007093111, 251075711557) (.node 1003 (168, 64171957028, 266636280247, 250704898693) .nil .nil) .nil) (.node 1044 (175, 67427854669, 280076885985, 263662735293) .nil .nil)))) (.node 1352 (217, 87386917459, 386028771192, 364465083028) (.node 1231 (202, 80177812445, 344010447033, 324538758467) (.node 1129 (189, 73997446861, 308867074738, 291004616632) (.node 1128 (188, 73525733753, 308395359677, 290532901571) (.node 1087 (181, 70233980204, 294730233003, 277672390127) .nil .nil) .nil) (.node 1181 (194, 76366181925, 326739031981, 308071958645) (.node 1180 (193, 75891447385, 326264294625, 307597221289) .nil .nil) .nil)) (.node 1290 (209, 83534133567, 364223141776, 343785914934) (.node 1289 (209, 83534133567, 363970729095, 343533502253) (.node 1232 (202, 80177812445, 344171370079, 324538758467) .nil .nil) .nil) (.node 1351 (217, 87386917459, 385684500620, 364120812456) .nil .nil))) (.node 1566 (246, 101569237245, 462458316504, 437515244374) (.node 1491 (237, 97140734666, 435378963792, 411562352984) (.node 1424 (224, 90785715464, 411528205555, 388838056069) (.node 1423 (224, 90785715464, 411226975153, 388536825667) .nil .nil) .nil) (.node 1492 (237, 97140734666, 435776357704, 411959746896) .nil .nil)) (.node 1644 (259, 108006876402, 490988934350, 464758477852) (.node 1643 (259, 108006876402, 490658759327, 464428302829) (.node 1567 (247, 102062947745, 462952034863, 438008962733) .nil .nil) .nil) (.node 1731 (269, 112994544120, 522545876305, 494867112393) .nil .nil)))))

def primeCkSub_3 : KvTree (ℕ × ℕ × ℕ × ℕ) :=
  (.node 2198 (327, 142490900300, 698526193504, 663444969476) (.node 2186 (327, 142490900300, 694130956766, 659210655784) (.node 2030 (308, 132732676455, 634523648723, 602178116477) (.node 1925 (293, 125089011806, 594796805216, 564060503430) (.node 1825 (281, 119019483088, 557465601768, 528338530442) (.node 1824 (281, 119019483088, 557177672599, 528050601273) .nil .nil) .nil) (.node 2029 (308, 132732676455, 634297667974, 601952135728) (.node 1926 (293, 125089011806, 595110398133, 564374096347) .nil .nil) .nil)) (.node 2184 (327, 142490900300, 693253394259, 658333093277) (.node 2141 (323, 140430145311, 676906077088, 642790391336) (.node 2140 (322, 139915517336, 676391385516, 642275699764) .nil .nil) .nil) (.node 2185 (327, 142490900300, 693661416758, 658741115776) .nil .nil))) (.node 2193 (327, 142490900300, 696516470977, 661435246949) (.node 2190 (327, 142490900300, 695358125795, 660276901767) (.node 2188 (327, 142490900300, 694554041835, 659633740853) (.node 2187 (327, 142490900300, 694130956766, 659210655784) .nil .nil) .nil) (.node 2192 (327, 142490900300, 696073923946, 660992699918) (.node 2191 (327, 142490900300, 695743748923, 660662524895) .nil .nil) .nil)) (.node 2196 (327, 142490900300, 697670466746, 662589242718) (.node 2195 (327, 142490900300, 697394584906, 662313360878) (.node 2194 (327, 142490900300, 696986256169, 661905032141) .nil .nil) .nil) (.node 2197 (327, 142490900300, 698186872604, 663105648576) .nil .nil)))) (.node 2212 (329, 143524110752, 703795524854, 668392454734) (.node 2204 (328, 143007444638, 700982861013, 665740713939) (.node 2201 (327, 142490900300, 699646368386, 664404221312) (.node 2200 (327, 142490900300, 699129846862, 663887699788) (.node 2199 (327, 142490900300, 698968923816, 663887699788) .nil .nil) .nil) (.node 2203 (328, 143007444638, 700559280619, 665317133545) (.node 2202 (327, 142490900300, 700042673883, 664800526809) .nil .nil) .nil)) (.node 2208 (329, 143524110752, 702180163599, 666938016525) (.node 2207 (329, 143524110752, 701969740745, 666727593671) (.node 2206 (328, 143007444638, 701453012307, 666210865233) .nil .nil) .nil) (.node 2209 (329, 143524110752, 702696928827, 667454781753) .nil .nil))) (.node 2217 (330, 144040959119, 705791288627, 670388218507) (.node 2215 (330, 144040959119, 704970588934, 669567518814) (.node 2214 (330, 144040959119, 704561651421, 669158581301) (.node 2213 (330, 144040959119, 704312435432, 668909365312) .nil .nil) .nil) (.node 2216 (330, 144040959119, 705348011158, 669944941038) .nil .nil)) (.node 2220 (330, 144040959119, 706890605503, 671487535383) (.node 2219 (330, 144040959119, 706648279468, 671245209348) (.node 2218 (330, 144040959119, 706261804038, 670858733918) .nil .nil) .nil) (.node 2221 (331, 144558049721, 707407758169, 672004688049) .nil .nil)))))

def primeCkSub_4 : KvTree (ℕ × ℕ × ℕ × ℕ) :=
  (.node 2250 (334, 146111006918, 718421755001, 682535915743) (.node 2237 (332, 145075622186, 713778860668, 678053944456) (.node 2229 (331, 144558049721, 710532204748, 674968211582) (.node 2226 (331, 144558049721, 709146960400, 673582967234) (.node 2224 (331, 144558049721, 708579283614, 673015290448) (.node 2223 (331, 144558049721, 708248135839, 672684142673) .nil .nil) .nil) (.node 2228 (331, 144558049721, 710088564971, 674524571805) (.node 2227 (331, 144558049721, 709664263949, 674100270783) .nil .nil) .nil)) (.node 2235 (331, 144558049721, 712836678464, 677111762252) (.node 2232 (331, 144558049721, 711642966169, 676078973003) (.node 2231 (331, 144558049721, 711412509291, 675848516125) .nil .nil) .nil) (.node 2236 (331, 144558049721, 713261226431, 677536310219) .nil .nil))) (.node 2244 (334, 146111006918, 716330610017, 680444770759) (.node 2241 (333, 145593254642, 714990494640, 679265578428) (.node 2239 (333, 145593254642, 714693948772, 678969032560) (.node 2238 (332, 145075622186, 714176254580, 678451338368) .nil .nil) .nil) (.node 2243 (334, 146111006918, 715979552621, 680254636409) (.node 2242 (333, 145593254642, 715461738682, 679736822470) .nil .nil) .nil)) (.node 2248 (334, 146111006918, 717903785306, 682017946048) (.node 2246 (334, 146111006918, 717211807875, 681325968617) (.node 2245 (334, 146111006918, 716740450463, 680854611205) .nil .nil) .nil) (.node 2249 (334, 146111006918, 718421755001, 682535915743) .nil .nil)))) (.node 2267 (336, 147147464929, 725376410561, 689168725211) (.node 2259 (335, 146628998193, 722048866834, 686002104530) (.node 2254 (335, 146628998193, 720019609385, 684133770127) (.node 2253 (335, 146628998193, 719809186531, 683923347273) (.node 2251 (335, 146628998193, 718939807796, 683053968538) .nil .nil) .nil) (.node 2257 (335, 146628998193, 721206338909, 685159576605) (.node 2256 (335, 146628998193, 720688131034, 684641368730) .nil .nil) .nil)) (.node 2265 (335, 146628998193, 724385923783, 688339161479) (.node 2264 (335, 146628998193, 724049218207, 688002455903) (.node 2260 (335, 146628998193, 722366121595, 686319359291) .nil .nil) .nil) (.node 2266 (335, 146628998193, 724857882589, 688650197239) .nil .nil))) (.node 2275 (338, 148184635029, 728079327962, 691871642612) (.node 2272 (337, 147665990861, 726990022418, 690782337068) (.node 2269 (337, 147665990861, 725894997694, 689687312344) (.node 2268 (336, 147147464929, 725376410561, 689168725211) .nil .nil) .nil) (.node 2273 (338, 148184635029, 727508727717, 691301042367) .nil .nil)) (.node 2280 (338, 148184635029, 730065171204, 693696562808) (.node 2279 (338, 148184635029, 729867571559, 693498963163) (.node 2276 (338, 148184635029, 728505059627, 692297374277) .nil .nil) .nil) (.node 2281 (339, 148703515047, 730584112214, 694215503818) .nil .nil)))))

def primeCkSub_5 : KvTree (ℕ × ℕ × ℕ × ℕ) :=
  (.node 2314 (344, 151300609070, 743377569099, 706365268519) (.node 2298 (342, 150261152900, 737286646398, 700757114956) (.node 2292 (340, 149222571410, 734936640544, 698407109102) (.node 2287 (340, 149222571410, 733052400893, 696683792497) (.node 2286 (339, 148703515047, 732533283642, 696164675246) (.node 2285 (339, 148703515047, 732208189661, 695839581265) .nil .nil) .nil) (.node 2291 (340, 149222571410, 734584162722, 698054631280) (.node 2290 (340, 149222571410, 734064951245, 697535419803) .nil .nil) .nil)) (.node 2296 (341, 149741803655, 736368066826, 699838535384) (.node 2295 (341, 149741803655, 736118850837, 699589319395) (.node 2293 (341, 149741803655, 735455933574, 698926402132) .nil .nil) .nil) (.node 2297 (342, 150261152900, 736887476787, 700357945345) .nil .nil))) (.node 2308 (342, 150261152900, 740951042262, 704099664728) (.node 2301 (342, 150261152900, 738462294672, 701610917138) (.node 2300 (342, 150261152900, 738016514989, 701165137455) (.node 2299 (342, 150261152900, 737806092135, 700954714601) .nil .nil) .nil) (.node 2305 (342, 150261152900, 739605298325, 702753920791) (.node 2304 (342, 150261152900, 739193687655, 702342310121) .nil .nil) .nil)) (.node 2311 (344, 151300609070, 742151542470, 705139241890) (.node 2310 (343, 150780851925, 741631724846, 704619424266) (.node 2309 (343, 150780851925, 741470801800, 704619424266) .nil .nil) .nil) (.node 2313 (344, 151300609070, 742904203411, 705891902831) .nil .nil)))) (.node 2340 (346, 152341567814, 753458335751, 716124189079) (.node 2326 (344, 151300609070, 747971131259, 710797907633) (.node 2320 (344, 151300609070, 745677782051, 708665481471) (.node 2317 (344, 151300609070, 744532023327, 707519722747) (.node 2316 (344, 151300609070, 744142647288, 707130346708) .nil .nil) .nil) (.node 2325 (344, 151300609070, 747497424753, 710324201127) (.node 2321 (344, 151300609070, 746197866779, 709024643153) .nil .nil) .nil)) (.node 2336 (345, 151821002233, 751975293939, 714641147267) (.node 2332 (344, 151300609070, 750354220009, 713020073337) (.node 2331 (344, 151300609070, 749926850579, 712753626953) .nil .nil) .nil) (.node 2337 (345, 151821002233, 752422109573, 715087962901) .nil .nil))) (.node 2349 (348, 153382985554, 757138751532, 719643681814) (.node 2346 (347, 152862190769, 755964094088, 718469024370) (.node 2345 (347, 152862190769, 755563536884, 718068467166) (.node 2341 (347, 152862190769, 753979018687, 716644872015) .nil .nil) .nil) (.node 2348 (348, 153382985554, 756912770783, 719417701065) .nil .nil)) (.node 2356 (349, 153903894647, 759681000215, 722025007451) (.node 2353 (349, 153903894647, 758439106829, 720944037111) (.node 2352 (349, 153903894647, 757918103057, 720423033339) .nil .nil) .nil) (.node 2357 (350, 154424974842, 760202140132, 722546147368) .nil .nil)))))

def primeCkSub_6 : KvTree (ℕ × ℕ × ℕ × ℕ) :=
  (.node 2403 (357, 158078025827, 777692974080, 739393289132) (.node 2384 (354, 156511676850, 770697210007, 732719371151) (.node 2376 (351, 154946452573, 767281069604, 729303230748) (.node 2366 (350, 154424974842, 763749216268, 725932300458) (.node 2365 (350, 154424974842, 763404945696, 725588029886) (.node 2361 (350, 154424974842, 761641036703, 723985043939) .nil .nil) .nil) (.node 2371 (351, 154946452573, 765701710083, 727884794273) (.node 2370 (350, 154424974842, 765180172854, 727363257044) .nil .nil) .nil)) (.node 2381 (353, 155989860227, 769437944212, 731460105356) (.node 2380 (352, 155468099966, 768916124613, 730938285757) (.node 2377 (352, 155468099966, 767802776399, 729824937543) .nil .nil) .nil) (.node 2383 (354, 156511676850, 770361399355, 732383560499) .nil .nil))) (.node 2395 (356, 157555760002, 775040098164, 736901336262) (.node 2390 (355, 157033662276, 773075253431, 734936491529) (.node 2389 (355, 157033662276, 772707728590, 734568966688) (.node 2388 (354, 156511676850, 772185683951, 734046922049) .nil .nil) .nil) (.node 2393 (356, 157555760002, 774428317094, 736289555192) (.node 2392 (355, 157033662276, 773906160219, 735767398317) .nil .nil) .nil)) (.node 2399 (357, 158078025827, 776915879207, 738616194259) (.node 2398 (356, 157555760002, 776393554326, 738093869378) (.node 2396 (356, 157555760002, 775469278450, 737330516548) .nil .nil) .nil) (.node 2402 (357, 158078025827, 777391743678, 739092058730) .nil .nil)))) (.node 2426 (360, 159646328245, 786989486841, 748207032755) (.node 2416 (358, 158600626592, 782881820464, 744421212470) (.node 2410 (357, 158078025827, 780530967157, 742070359163) (.node 2408 (357, 158078025827, 779714030789, 741414345841) (.node 2407 (357, 158078025827, 779461618108, 741161933160) .nil .nil) .nil) (.node 2415 (358, 158600626592, 782545114888, 744084506894) (.node 2411 (358, 158600626592, 781053626795, 742593018801) .nil .nil) .nil)) (.node 2422 (359, 159123394203, 785373235138, 746590781052) (.node 2420 (359, 159123394203, 784651945497, 745869491411) (.node 2419 (359, 159123394203, 784330099405, 745869491411) .nil .nil) .nil) (.node 2423 (360, 159646328245, 785896227870, 747113773784) .nil .nil))) (.node 2437 (361, 160169649030, 791073169271, 752129792139) (.node 2433 (360, 159646328245, 789431763406, 750488386274) (.node 2432 (360, 159646328245, 788982246020, 750038868888) (.node 2427 (360, 159646328245, 787438838505, 748656384419) .nil .nil) .nil) (.node 2436 (360, 159646328245, 790549790008, 751606412876) .nil .nil)) (.node 2446 (362, 160693079904, 794770980139, 755666679961) (.node 2442 (362, 160693079904, 793128611134, 754024310956) (.node 2441 (362, 160693079904, 792725362053, 753781984921) .nil .nil) .nil) (.node 2447 (363, 161216675574, 795294634139, 756190333961) .nil .nil)))))

def primeCkSub_7 : KvTree (ℕ × ℕ × ℕ × ℕ) :=
  (.node 2531 (370, 164890031938, 828060140309, 787668455763) (.node 2484 (367, 163313460501, 809690428457, 770103359141) (.node 2472 (365, 162264741715, 804878911266, 765452764996) (.node 2459 (364, 161740599628, 799790269431, 760525046207) (.node 2458 (363, 161216675574, 799266287224, 760001064000) (.node 2453 (363, 161216675574, 797412996587, 758147773363) .nil .nil) .nil) (.node 2467 (365, 162264741715, 802922774829, 763496628559) (.node 2466 (364, 161740599628, 802398574705, 762972428435) .nil .nil) .nil)) (.node 2478 (367, 163313460501, 807271544813, 767684475497) (.node 2477 (367, 163313460501, 806997900416, 767410831100) (.node 2473 (366, 162789046864, 805403274365, 765977128095) .nil .nil) .nil) (.node 2483 (367, 163313460501, 809480005603, 769892936287) .nil .nil))) (.node 2514 (368, 163838575065, 821185064607, 781115226153) (.node 2502 (367, 163313460501, 816432971628, 776524056220) (.node 2492 (367, 163313460501, 812938228657, 773190236295) (.node 2491 (367, 163313460501, 812636998255, 772889005893) .nil .nil) .nil) (.node 2503 (368, 163838575065, 816958143714, 777049228306) .nil .nil)) (.node 2526 (369, 164364170631, 826096061437, 785865299937) (.node 2525 (369, 164364170631, 825690542670, 785459781170) (.node 2515 (368, 163838575065, 821602527355, 781532688901) .nil .nil) .nil) (.node 2530 (369, 164364170631, 827534221869, 787142537323) .nil .nil)))) (.node 2594 (378, 169103600194, 852997350334, 811640127512) (.node 2557 (375, 167521557916, 838366961318, 797492507634) (.node 2548 (372, 165942283900, 834703753146, 793990222508) (.node 2538 (370, 164890031938, 830809301173, 790417616627) (.node 2537 (370, 164890031938, 830550918559, 790159234013) .nil .nil) .nil) (.node 2556 (374, 166995010564, 837840357185, 796965903501) (.node 2549 (373, 166468620908, 835230147042, 794516616404) .nil .nil) .nil)) (.node 2582 (376, 168048680338, 848340206397, 807143906621) (.node 2570 (375, 167521557916, 843350024067, 802314647337) (.node 2569 (375, 167521557916, 842977631826, 801942255096) .nil .nil) .nil) (.node 2583 (376, 168048680338, 848589422386, 807393122610) .nil .nil))) (.node 2622 (381, 170687809982, 864175034661, 822335042701) (.node 2609 (379, 169631498941, 858996248084, 817317179170) (.node 2608 (378, 169103600194, 858468293237, 816789224323) (.node 2595 (378, 169103600194, 853343184743, 811985961921) .nil .nil) .nil) (.node 2621 (381, 170687809982, 863767012162, 821927020202) .nil .nil)) (.node 2655 (383, 171745192764, 877090356864, 834767595766) (.node 2638 (382, 171216323389, 870522682957, 828521767951) (.node 2637 (382, 171216323389, 870040528226, 828039613220) .nil .nil) .nil) (.node 2656 (383, 171745192764, 877386902732, 835064141634) .nil .nil)))))

def primeCkSub_8 : KvTree (ℕ × ℕ × ℕ × ℕ) :=
  (.node 2802 (408, 185013660757, 935719787369, 890822257535) (.node 2724 (397, 179163683063, 904746911400, 861136765934) (.node 2698 (392, 176511467495, 894291632030, 851003332656) (.node 2677 (388, 174391863255, 885850749408, 842884296126) (.node 2676 (387, 173862237390, 885321068287, 842354615005) (.node 2671 (387, 173862237390, 883787735026, 840982204790) .nil .nil) .nil) (.node 2686 (389, 174921639399, 889605179616, 846477803288) (.node 2685 (389, 174921639399, 889121814538, 845994438210) .nil .nil) .nil)) (.node 2712 (395, 178102489703, 899782602309, 856333379889) (.node 2711 (395, 178102489703, 899465347548, 856016125128) (.node 2699 (393, 177041642748, 894821862276, 851533562902) .nil .nil) .nil) (.node 2723 (397, 179163683063, 904382843996, 860772698530) .nil .nil))) (.node 2764 (402, 181819690859, 920535565743, 876281728093) (.node 2748 (400, 180756778487, 914285103437, 870353111879) (.node 2736 (399, 180225566727, 909481886840, 865710818328) (.node 2735 (399, 180225566727, 909284287195, 865513218683) .nil .nil) .nil) (.node 2763 (402, 181819690859, 920096795757, 875842958107) (.node 2749 (401, 181288185873, 914816565238, 870884573680) .nil .nil) .nil)) (.node 2790 (405, 183416001015, 930971274431, 886234667643) (.node 2777 (404, 182883623958, 925831226923, 881416466227) (.node 2776 (403, 182351536333, 925299085197, 880884324501) .nil .nil) .nil) (.node 2791 (406, 183948426189, 931503753553, 886767146765) .nil .nil)))) (.node 2866 (416, 189282018439, 961554690221, 915691622111) (.node 2835 (411, 186612896895, 948887375428, 903507076456) (.node 2819 (410, 186079469140, 942720912231, 897501536305) (.node 2818 (409, 185546373916, 942187763362, 896968387436) (.node 2803 (409, 185546373916, 936252554345, 891355024511) .nil .nil) .nil) (.node 2824 (410, 186079469140, 944721758310, 899502382384) (.node 2823 (410, 186079469140, 944328063264, 899108687338) .nil .nil) .nil)) (.node 2851 (414, 188213936519, 955416329076, 909714184012) (.node 2850 (413, 187680083630, 954882422878, 909180277814) (.node 2836 (411, 186612896895, 949327871390, 903947572418) .nil .nil) .nil) (.node 2865 (416, 189282018439, 961066971680, 915203903570) .nil .nil))) (.node 2916 (421, 191956420618, 981457326780, 934628720394) (.node 2900 (419, 190886149760, 975107880564, 928762043316) (.node 2884 (417, 189816527342, 968769538975, 922584624773) (.node 2883 (417, 189816527342, 968458503215, 922273589013) .nil .nil) .nil) (.node 2901 (419, 190886149760, 975569205901, 929223368653) .nil .nil)) (.node 2937 (423, 193027428458, 990226851826, 943076399348) (.node 2936 (423, 193027428458, 989764698378, 942775168946) (.node 2917 (422, 192491809678, 981992768483, 935164162097) .nil .nil) .nil) (.node 2956 (425, 194099534252, 997710150892, 950398775368) .nil .nil)))))

def primeCkSub_9 : KvTree (ℕ × ℕ × ℕ × ℕ) :=
  (.node 3169 (449, 207024818384, 1084204029908, 1033352347372) (.node 3063 (438, 201086277530, 1041498445222, 992416916192) (.node 2998 (429, 196245472198, 1014886872512, 966931804804) (.node 2983 (429, 196245472198, 1008907427681, 961113283019) (.node 2974 (429, 196245472198, 1005374706214, 957741484598) (.node 2973 (429, 196245472198, 1004884504966, 957251283350) .nil .nil) .nil) (.node 2997 (429, 196245472198, 1014396131804, 966441064096) (.node 2984 (429, 196245472198, 1009304821593, 961510676931) .nil .nil) .nil)) (.node 3040 (435, 199471110875, 1031814220039, 983054537101) (.node 3019 (433, 198395230841, 1023494342067, 975217428267) (.node 3018 (432, 197857534768, 1022956594314, 974679680514) .nil .nil) .nil) (.node 3041 (436, 200009294309, 1032352454956, 983592772018) .nil .nil))) (.node 3140 (446, 205402135397, 1072250381258, 1022042390906) (.node 3088 (441, 202703153534, 1051094486288, 1001691111166) (.node 3087 (441, 202703153534, 1050741309320, 1001337934198) (.node 3064 (438, 201086277530, 1041897614833, 992816085803) .nil .nil) .nil) (.node 3114 (443, 203782055996, 1062007795464, 1012121651204) (.node 3113 (443, 203782055996, 1061661961055, 1011775816795) .nil .nil) .nil)) (.node 3163 (447, 205942959047, 1081790330069, 1031099570579) (.node 3162 (446, 205402135397, 1081249455969, 1030558696479) (.node 3141 (446, 205402135397, 1072643311422, 1022435321070) .nil .nil) .nil) (.node 3168 (448, 206483867528, 1083663028650, 1032811346114) .nil .nil)))) (.node 3353 (472, 219513499295, 1159934029716, 1106346655398) (.node 3257 (460, 212986603906, 1120352778525, 1068213711621) (.node 3225 (456, 210816232329, 1107188252589, 1055531954823) (.node 3198 (452, 208648769176, 1096251121230, 1045077592602) (.node 3197 (452, 208648769176, 1095829769955, 1044656241327) .nil .nil) .nil) (.node 3256 (459, 212443814569, 1119809939469, 1067670872565) (.node 3226 (456, 210816232329, 1107683912843, 1056027615077) .nil .nil) .nil)) (.node 3322 (467, 216791651609, 1147270273447, 1094004745221) (.node 3292 (462, 214072511682, 1134835376471, 1082052617383) (.node 3291 (462, 214072511682, 1134384873256, 1081602114168) .nil .nil) .nil) (.node 3323 (468, 217335787491, 1147814458567, 1094548930341) .nil .nil))) (.node 3418 (480, 223876186827, 1186942742930, 1132228907290) (.node 3386 (476, 221693494285, 1173629495236, 1119559351780) (.node 3385 (476, 221693494285, 1173130586083, 1119060442627) (.node 3354 (472, 219513499295, 1160358577683, 1106771203365) .nil .nil) .nil) (.node 3417 (480, 223876186827, 1186443202452, 1131729366812) .nil .nil)) (.node 3490 (487, 227703709729, 1216618549678, 1160778252716) (.node 3457 (483, 225515931805, 1202878368673, 1147520840849) (.node 3456 (482, 224969142443, 1202331530980, 1146974003156) .nil .nil) .nil) (.node 3491 (488, 228251156000, 1217166044065, 1161325747103) .nil .nil)))))

def primeCkSub_10 : KvTree (ℕ × ℕ × ℕ × ℕ) :=
  (.node 3945 (547, 260796947585, 1407636699841, 1344554865809) (.node 3705 (517, 244185302780, 1306486186059, 1247266505131) (.node 3630 (507, 238677657988, 1275005308397, 1216751165745) (.node 3559 (499, 234281809199, 1245663700470, 1188696942186) (.node 3558 (498, 233733068101, 1245114911671, 1188148153387) (.node 3527 (492, 230442664799, 1232273536370, 1175789547224) .nil .nil) .nil) (.node 3594 (503, 236478502407, 1260020010085, 1202570482663) (.node 3593 (503, 236478502407, 1259590829799, 1202141302377) .nil .nil) .nil)) (.node 3670 (511, 240878847444, 1291859769332, 1233122857542) (.node 3669 (511, 240878847444, 1291463463835, 1232726552045) (.node 3631 (508, 239227743385, 1275555441078, 1217301298426) .nil .nil) .nil) (.node 3704 (517, 244185302780, 1306116451128, 1246896770200) .nil .nil))) (.node 3822 (530, 251367498970, 1355585262570, 1294434505090) (.node 3780 (526, 249154697569, 1337525941665, 1277018876369) (.node 3741 (522, 246944341827, 1321701891526, 1261838518414) (.node 3740 (522, 246944341827, 1321223498096, 1261360124984) .nil .nil) .nil) (.node 3821 (530, 251367498970, 1355413127284, 1294262369804) (.node 3781 (526, 249154697569, 1338078773055, 1277571707759) .nil .nil) .nil)) (.node 3906 (539, 256354802819, 1390855208585, 1328256143691) (.node 3863 (536, 254691070424, 1373134916891, 1311340467227) (.node 3862 (535, 254136827975, 1372580628359, 1310786178695) .nil .nil) .nil) (.node 3907 (540, 256909805428, 1391410257072, 1328811192178) .nil .nil)))) (.node 4171 (573, 275295956731, 1503728820911, 1436784833775) (.node 4077 (561, 268592807078, 1463784101685, 1398449345009) (.node 3991 (550, 262465056052, 1427268327422, 1363542801206) (.node 3990 (550, 262465056052, 1426711868111, 1362986341895) (.node 3946 (547, 260796947585, 1408145881477, 1345064047445) .nil .nil) .nil) (.node 4032 (557, 266362649946, 1444400484342, 1379709419850) (.node 4031 (557, 266362649946, 1444400484342, 1379709419850) .nil .nil) .nil)) (.node 4126 (566, 271383504687, 1484427580152, 1418127285200) (.node 4125 (566, 271383504687, 1483915378297, 1417615083345) (.node 4078 (561, 268592807078, 1464295491760, 1398960735084) .nil .nil) .nil) (.node 4170 (573, 275295956731, 1503169400719, 1436225413583) .nil .nil))) (.node 4316 (590, 284825362126, 1566058275667, 1496861365887) (.node 4266 (585, 282019578911, 1544307371336, 1475915076786) (.node 4220 (578, 278095601361, 1524817153832, 1457229474512) (.node 4219 (578, 278095601361, 1524457992150, 1456870312830) .nil .nil) .nil) (.node 4267 (585, 282019578911, 1544868318550, 1476476024000) .nil .nil)) (.node 4366 (596, 288198139957, 1587607498236, 1517605973226) (.node 4365 (596, 288198139957, 1587091527804, 1517090002794) (.node 4317 (590, 284825362126, 1566546274646, 1497349364866) .nil .nil) .nil) (.node 4420 (600, 290449587952, 1610438964961, 1539632824721) .nil .nil)))))

def primeCkSub_11 : KvTree (ℕ × ℕ × ℕ × ℕ) :=
  (.node 5069 (677, 334182549995, 1893719452074, 1812614236890) (.node 4757 (640, 313076815289, 1756838360100, 1680560836296) (.node 4584 (620, 301738231961, 1681671710835, 1608290801859) (.node 4526 (615, 298911310452, 1656417663791, 1583841370045) (.node 4475 (607, 294394954686, 1634263563928, 1562652808458) (.node 4474 (607, 294394954686, 1633915441196, 1562304685726) .nil .nil) .nil) (.node 4583 (620, 301738231961, 1681319233013, 1607938324037) (.node 4527 (615, 298911310452, 1656835126539, 1584258832793) .nil .nil) .nil)) (.node 4697 (634, 309670157313, 1730879283153, 1655567297625) (.node 4642 (626, 305135229744, 1706655597442, 1632148227144) (.node 4641 (626, 305135229744, 1706135512714, 1631789065462) .nil .nil) .nil) (.node 4698 (634, 309670157313, 1731105263902, 1655793278374) .nil .nil))) (.node 4943 (661, 325037657610, 1838245652948, 1759071514316) (.node 4816 (648, 317626229555, 1782307797803, 1705225658769) (.node 4815 (648, 317626229555, 1782055385122, 1704973246088) (.node 4758 (640, 313076815289, 1757286377226, 1681008853422) .nil .nil) .nil) (.node 4882 (653, 320473865084, 1811252121703, 1733043521347) (.node 4881 (653, 320473865084, 1810728632410, 1732520032054) .nil .nil) .nil)) (.node 5005 (670, 330178889343, 1865139860582, 1784839260628) (.node 5004 (670, 330178889343, 1864806802250, 1784667125342) (.node 4944 (661, 325037657610, 1838556688708, 1759382550076) .nil .nil) .nil) (.node 5068 (677, 334182549995, 1893146951016, 1812041735832) .nil .nil)))) (.node 5482 (724, 361218536513, 2076669753132, 1988644846970) (.node 5272 (698, 346229761278, 1983084393388, 1898599794238) (.node 5199 (692, 342782090885, 1950894710462, 1867697495680) (.node 5133 (685, 338765374626, 1921548386493, 1839316709987) (.node 5132 (685, 338765374626, 1921048761347, 1838817084841) .nil .nil) .nil) (.node 5271 (698, 346229761278, 1982648805881, 1898164206731) (.node 5200 (692, 342782090885, 1951066845748, 1867869630966) .nil .nil) .nil)) (.node 5415 (714, 355445634169, 2046774545001, 1959876100161) (.node 5343 (706, 350833451243, 2014925461254, 1929153477736) (.node 5342 (706, 350833451243, 2014423150945, 1928651167427) .nil .nil) .nil) (.node 5416 (714, 355445634169, 2047211941182, 1960313496342) .nil .nil))) (.node 5637 (739, 369895587398, 2145543481271, 2055104729419) (.node 5557 (733, 366421844676, 2110190585871, 2021039218387) (.node 5556 (732, 365843192407, 2109611879521, 2020460512037) (.node 5483 (725, 361796264592, 2077247535717, 1989222629555) .nil .nil) .nil) (.node 5636 (739, 369895587398, 2145037575988, 2054598824136) .nil .nil)) (.node 5782 (758, 380920495090, 2210733053654, 2118041379158) (.node 5707 (751, 376854816070, 2177131375420, 2085566162246) (.node 5706 (751, 376854816070, 2176550911397, 2084985698223) .nil .nil) .nil) (.node 5783 (759, 381501799504, 2211314410969, 2118622736473) .nil .nil)))))

def primeCkSub_12 : KvTree (ℕ × ℕ × ℕ × ℕ) :=
  (.node 6762 (870, 446614063906, 2656126999991, 2547664866987) (.node 6257 (813, 413034306219, 2425385084455, 2325130026797) (.node 6090 (794, 401905948635, 2349751567682, 2252071278760) (.node 5931 (779, 393144748457, 2277732642321, 2182466199089) (.node 5930 (779, 393144748457, 2277297054814, 2182030611582) (.node 5857 (770, 387901878835, 2244564970172, 2150585911308) .nil .nil) .nil) (.node 6013 (785, 396646086786, 2315052524693, 2218659620139) (.node 6012 (785, 396646086786, 2314599148007, 2218206243453) .nil .nil) .nil)) (.node 6173 (804, 407758436206, 2387699913926, 2288571317590) (.node 6172 (803, 407172728723, 2387114155361, 2287985559025) (.node 6091 (795, 402490736620, 2350336407115, 2252656118193) .nil .nil) .nil) (.node 6256 (812, 412447691667, 2424798419175, 2324543361517) .nil .nil))) (.node 6501 (842, 430078858008, 2536731324866, 2432453191058) (.node 6415 (834, 425369052545, 2497472596916, 2394481847476) (.node 6336 (824, 419491424847, 2461092300726, 2359388935654) (.node 6335 (824, 419491424847, 2460931377680, 2359388935654) .nil .nil) .nil) (.node 6500 (842, 430078858008, 2536215848035, 2432098637273) (.node 6416 (834, 425369052545, 2497874848992, 2394884099552) .nil .nil) .nil)) (.node 6674 (860, 440700873659, 2615769920395, 2508595171759) (.node 6585 (852, 435976266587, 2574963723387, 2469398205211) (.node 6584 (852, 435976266587, 2574555394650, 2468989876474) .nil .nil) .nil) (.node 6675 (860, 440700873659, 2616071150797, 2508896402161) .nil .nil)))) (.node 7217 (922, 477498571384, 2866290892997, 2750426299877) (.node 7029 (904, 466781640464, 2779385856115, 2666417877823) (.node 6852 (881, 453128757893, 2697809188156, 2587898747738) (.node 6851 (881, 453128757893, 2697383220987, 2587472780569) (.node 6763 (871, 447205877529, 2656718862448, 2548256729444) .nil .nil) .nil) (.node 6945 (890, 458466054824, 2740446505225, 2628926834347) (.node 6944 (890, 458466054824, 2740034604004, 2628514933126) .nil .nil) .nil)) (.node 7123 (912, 471540631297, 2823207278866, 2708951916206) (.node 7122 (912, 471540631297, 2822611945355, 2708356582695) (.node 7030 (904, 466781640464, 2779825781795, 2666857803503) .nil .nil) .nil) (.node 7216 (922, 477498571384, 2865825272530, 2749960679410) .nil .nil))) (.node 7514 (951, 494827799744, 3004770616428, 2884078331928) (.node 7413 (940, 488244443704, 2957579556410, 2838657425416) (.node 7312 (932, 483464619033, 2910344555056, 2793031654522) (.node 7311 (932, 483464619033, 2909933529287, 2792620628753) .nil .nil) .nil) (.node 7414 (940, 488244443704, 2958131061236, 2839048007196) .nil .nil)) (.node 7607 (967, 504416856650, 3048237777393, 2926258108525) (.node 7606 (966, 503817148539, 3047638022907, 2925658354039) (.node 7515 (951, 494827799744, 3005114081726, 2884421797226) .nil .nil) .nil) (.node 7702 (977, 510419138202, 3092474920821, 2968886021493) .nil .nil)))))

def primeCkSub_13 : KvTree (ℕ × ℕ × ℕ × ℕ) :=
  (.node 8867 (1106, 588541860969, 3644178937078, 3501762041368) (.node 8324 (1044, 550839208229, 3385623520880, 3252057392700) (.node 8010 (1008, 529076073135, 3237326027848, 3108587591048) (.node 7905 (998, 523049409152, 3187780831264, 3060973471016) (.node 7804 (987, 516428491114, 3140504781771, 3015306651983) (.node 7803 (987, 516428491114, 3139996352729, 3014798222941) .nil .nil) .nil) (.node 8009 (1008, 529076073135, 3237024797446, 3108286360646) (.node 7906 (998, 523049409152, 3188336648278, 3061529288030) .nil .nil) .nil)) (.node 8220 (1030, 542364959302, 3336359061597, 3204402163877) (.node 8113 (1020, 536320024954, 3286037430072, 3155689762812) (.node 8112 (1020, 536320024954, 3285563948587, 3155216281327) .nil .nil) .nil) (.node 8221 (1031, 542969867745, 3336964035436, 3205007137716) .nil .nil))) (.node 8655 (1077, 570874937042, 3542995040581, 3404118451883) (.node 8432 (1055, 557508200287, 3436809984615, 3301473702929) (.node 8431 (1055, 557508200287, 3436389393387, 3301053111701) (.node 8325 (1044, 550839208229, 3385865846915, 3252299718735) .nil .nil) .nil) (.node 8543 (1066, 564186920859, 3489779460207, 3352673025015) (.node 8542 (1065, 563579448638, 3489171924266, 3352065489074) .nil .nil) .nil)) (.node 8761 (1093, 580615903269, 3593242102959, 3452595360755) (.node 8760 (1092, 580006692956, 3592632830019, 3451986087815) (.node 8656 (1077, 570874937042, 3543417385361, 3404540796663) .nil .nil) .nil) (.node 8866 (1105, 587931858738, 3643568872707, 3501151976997) .nil .nil)))) (.node 9538 (1180, 633875708034, 3966341640276, 3813142900484) (.node 9203 (1141, 609939826676, 3805460239933, 3657732883705) (.node 9091 (1128, 601982029432, 3751328416558, 3605371213836) (.node 8980 (1116, 594647007627, 3698059733108, 3553872683892) (.node 8979 (1116, 594647007627, 3697649892662, 3553462843446) .nil .nil) .nil) (.node 9202 (1140, 609327327997, 3804847680604, 3657120324376) (.node 9092 (1128, 601982029432, 3751847121857, 3605889919135) .nil .nil) .nil)) (.node 9430 (1166, 625273588152, 3914169768460, 3762741182174) (.node 9319 (1153, 617294981777, 3860884141136, 3711064785310) (.node 9318 (1152, 616681671168, 3860270770346, 3710451414520) .nil .nil) .nil) (.node 9431 (1167, 625887700985, 3914783941017, 3763355354731) .nil .nil))) (.node 9767 (1204, 648653265427, 4077000812805, 3920261766001) (.node 9652 (1192, 641259843104, 4021333670081, 3866364776783) (.node 9651 (1192, 641259843104, 4020810976455, 3865842083157) (.node 9539 (1181, 634490613609, 3966956605127, 3813757865335) .nil .nil) .nil) (.node 9766 (1203, 648036801915, 4076384290872, 3919645244068) .nil .nil)) (.node 9992 (1229, 664082548327, 4186229611264, 4025789334402) (.node 9877 (1218, 657289288556, 4130387460724, 3971878260414) (.node 9876 (1218, 657289288556, 4129900780506, 3971391580196) .nil .nil) .nil) (.node 9993 (1229, 664082548327, 4186773957723, 4026333680861) .nil .nil)))))

def primeCkSub_14 : KvTree (ℕ × ℕ × ℕ × ℕ) :=
  (.node 11471 (1383, 759980106684, 4912232375659, 4728136411035) (.node 10698 (1304, 710606797090, 4530912795604, 4359046982476) (.node 10456 (1278, 694439519546, 4412385512377, 4244542775399) (.node 10225 (1254, 679553487310, 4299696307317, 4135554800397) (.node 10224 (1254, 679553487310, 4299292729425, 4135151222505) (.node 10109 (1241, 671504323441, 4243323548556, 4080952195142) .nil .nil) .nil) (.node 10337 (1269, 688853254241, 4354358306474, 4188446646048) (.node 10336 (1268, 688232943194, 4353737939016, 4187826278590) .nil .nil) .nil)) (.node 10579 (1290, 701895872049, 4472878805846, 4303104992316) (.node 10578 (1290, 701895872049, 4472256930548, 4302483117018) (.node 10457 (1279, 695060605125, 4413006653981, 4245163917003) .nil .nil) .nil) (.node 10697 (1304, 710606797090, 4530410410101, 4358544596973) .nil .nil))) (.node 11076 (1342, 734310011761, 4716660905036, 4538840939206) (.node 10947 (1329, 726190931453, 4653350397871, 4477461508593) (.node 10824 (1315, 717458840775, 4593003270074, 4419045457348) (.node 10823 (1315, 717458840775, 4592593131039, 4418796241359) .nil .nil) .nil) (.node 11075 (1342, 734310011761, 4716202705104, 4538382739274) (.node 10948 (1329, 726190931453, 4653750955075, 4477862065797) .nil .nil) .nil)) (.node 11335 (1370, 751830081997, 4844655094604, 4662651129578) (.node 11205 (1356, 743064201046, 4780490417492, 4600578452064) (.node 11204 (1356, 743064201046, 4780193871624, 4600281906196) .nil .nil) .nil) (.node 11336 (1370, 751830081997, 4845142065756, 4663138100730) .nil .nil)))) (.node 12192 (1457, 806555008120, 5270660229926, 5074816882944) (.node 11900 (1425, 786379447341, 5125106221342, 4934090565740) (.node 11612 (1396, 768139632052, 4982249040714, 4795900153446) (.node 11611 (1396, 768139632052, 4981713921799, 4795365034531) (.node 11472 (1383, 759980106684, 4912599900500, 4728503935876) .nil .nil) .nil) (.node 11757 (1409, 776310305196, 5054021167820, 4865258434862) (.node 11756 (1409, 776310305196, 5053465913558, 4864703180600) .nil .nil) .nil)) (.node 12043 (1443, 797721746715, 5196205163312, 5002775662020) (.node 12042 (1442, 797091196107, 5195574560950, 5002145059658) (.node 11901 (1425, 786379447341, 5125662292454, 4934646636852) .nil .nil) .nil) (.node 12191 (1457, 806555008120, 5270335135945, 5074491788963) .nil .nil))) (.node 12637 (1509, 839450878405, 5493139774984, 5290215813978) (.node 12489 (1490, 827416988387, 5419168740188, 5218497701826) (.node 12341 (1473, 816662902406, 5345106928500, 5147010658874) (.node 12340 (1473, 816662902406, 5344605299830, 5146509030204) .nil .nil) .nil) (.node 12490 (1490, 827416988387, 5419647234934, 5218976196572) .nil .nil)) (.node 12797 (1525, 849597526008, 5573796665788, 5368297936046) (.node 12796 (1525, 849597526008, 5573162015349, 5367663285607) (.node 12638 (1509, 839450878405, 5493727070032, 5290803109026) .nil .nil) .nil) (.node 12958 (1542, 860393267132, 5654774894268, 5446540472744) .nil .nil)))))

def primeCkSub_15 : KvTree (ℕ × ℕ × ℕ × ℕ) :=
  (.node 15330 (1791, 1020082628112, 6862275990625, 6615902807199) (.node 14094 (1662, 936989920150, 6229614480643, 6003195754921) (.node 13487 (1599, 896689915359, 5921674500962, 5704911158000) (.node 13304 (1579, 883935733934, 5829100504739, 5615555622697) (.node 13127 (1562, 873110683942, 5739416072480, 5528606882220) (.node 13126 (1561, 872474369181, 5738779708176, 5527970517916) .nil .nil) .nil) (.node 13486 (1598, 896051784234, 5921036320933, 5704272977971) (.node 13305 (1579, 883935733934, 5829556034280, 5616011152238) .nil .nil) .nil)) (.node 13882 (1640, 922896865236, 6121629864256, 5898590522500) (.node 13686 (1616, 907547612943, 6022505707989, 5802523904107) (.node 13685 (1616, 907547612943, 6021986766979, 5802004963097) .nil .nil) .nil) (.node 13883 (1641, 923536958508, 6122270005772, 5899230664016) .nil .nil))) (.node 14562 (1707, 965895820242, 6468274383076, 6234453197238) (.node 14327 (1681, 949182625629, 6348883653275, 6118763697495) (.node 14326 (1680, 948540438270, 6348241418343, 6118121462563) (.node 14095 (1662, 936989920150, 6230147629512, 6003728903790) .nil .nil) .nil) (.node 14561 (1707, 965895820242, 6467825031412, 6234003845574) .nil .nil)) (.node 15068 (1759, 999404535224, 6727764338200, 6485575153970) (.node 14807 (1734, 983281269209, 6593833796085, 6355667688005) (.node 14806 (1734, 983281269209, 6593189353832, 6355023245752) .nil .nil) .nil) (.node 15069 (1759, 999404535224, 6728336240697, 6486147056467) .nil .nil)))) (.node 16868 (1944, 1119511417504, 7658639218367, 7387483885857) (.node 16201 (1883, 1079752963984, 7312074811208, 7051701322780) (.node 15611 (1820, 1038855314752, 7007376381846, 6756336430086) (.node 15610 (1820, 1038855314752, 7006728390846, 6755688439086) (.node 15331 (1792, 1020729379927, 6862922788669, 6616549605243) .nil .nil) .nil) (.node 15899 (1852, 1059608808270, 7155883683767, 6900337886719) (.node 15898 (1852, 1059608808270, 7155234465659, 6899688668611) .nil .nil) .nil)) (.node 16525 (1913, 1099286797911, 7479939670956, 7214255722010) (.node 16524 (1913, 1099286797911, 7479503880061, 7213819931115) (.node 16202 (1883, 1079752963984, 7312678804637, 7052305316209) .nil .nil) .nil) (.node 16867 (1944, 1119511417504, 7658079020749, 7386923688239) .nil .nil))) (.node 17965 (2059, 1194864914045, 8232686782337, 7943829914767) (.node 17580 (2021, 1169910913007, 8030345715723, 7747603923901) (.node 17217 (1983, 1145010309154, 7840657953062, 7563870313942) (.node 17216 (1983, 1145010309154, 7840150844170, 7563363205050) .nil .nil) .nil) (.node 17581 (2022, 1170566823221, 8031001688451, 7748259896629) .nil .nil)) (.node 18358 (2103, 1223821689980, 8439629888888, 8144657945570) (.node 18357 (2103, 1223821689980, 8439017541248, 8144045597930) (.node 17966 (2059, 1194864914045, 8233297687609, 7944440820039) .nil .nil) .nil) (.node 18498 (2118, 1233707962466, 8513179504116, 8215954638154) .nil .nil)))))

def primeCkTree : KvTree (ℕ × ℕ × ℕ × ℕ) :=
  (.node 2670 (386, 173332762143, 883258204451, 840452674215) (.node 2222 (331, 144558049721, 707878400908, 672314407742) (.node 708 (126, 45165292507, 171840826065, 160737135891) (.node 397 (78, 24879245877, 81470575965, 75194577171) primeCkSub_0 primeCkSub_1) (.node 1732 (269, 112994544120, 522953281396, 495274517484) primeCkSub_2 primeCkSub_3)) (.node 2360 (350, 154424974842, 761193535508, 723537542744) (.node 2282 (339, 148703515047, 730925950333, 694557341937) primeCkSub_4 primeCkSub_5) (.node 2452 (363, 161216675574, 796889199363, 757784899185) primeCkSub_6 primeCkSub_7))) (.node 5856 (769, 387319697888, 2243982736701, 2150003677837) (.node 3526 (491, 229894529919, 1231725353597, 1175241364451) (.node 2957 (426, 194635837501, 998246506396, 950935130872) primeCkSub_8 primeCkSub_9) (.node 4421 (601, 291012891942, 1611002331201, 1540196190961) primeCkSub_10 primeCkSub_11)) (.node 10108 (1241, 671504323441, 4242704717262, 4080494286894) (.node 7703 (978, 511019688150, 3093075516911, 2969486617583) primeCkSub_12 primeCkSub_13) (.node 12959 (1543, 861028717130, 5655410394123, 5447175972599) primeCkSub_14 primeCkSub_15))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
private theorem primeCkTree_toList : primeCkTree.toList = pCk_0 ++ pCk_1 ++ pCk_2 ++ pCk_3 ++ pCk_4 ++ pCk_5 ++ pCk_6 ++ pCk_7 ++ pCk_8 ++ pCk_9 ++ pCk_10 ++ pCk_11 ++ pCk_12 ++ pCk_13 ++ pCk_14 ++ pCk_15 ++ pCk_16 ++ pCk_17 ++ pCk_18 := rfl

private theorem primeSpec_zero :
    (0, 0, 0, 0) = (primeSpecPi 0, primeSpecTh lloFast 0, primeSpecW lhiFast 7 0, primeSpecW lhiFast 11 0) := by
  simp [primeSpecPi, primeSpecTh, primeSpecW]

set_option maxHeartbeats 800000 in
theorem primeCkTree_sound {n pi th w4 w5 : ℕ}
    (h : primeCkTree.find n = some (pi, th, w4, w5)) :
    (pi, th, w4, w5) = (primeSpecPi n, primeSpecTh lloFast n,
      primeSpecW lhiFast 7 n, primeSpecW lhiFast 11 n) := by
  have hmem := KvTree.mem_toList_of_find h
  rw [primeCkTree_toList] at hmem

  have h0 := walkPrimeChunk_sound lloFast lhiFast 1000 1 (0, 0, 0, 0) pCk_0 (by decide) (by decide) primeSpec_zero (by rw [pChunk_0]) (by rw [pChunk_0])
  rw [pChunk_0] at h0
  have h1 := walkPrimeChunk_sound lloFast lhiFast 1000 1001 (168, 64171957028, 265495977870, 249725519362) pCk_1 (by decide) (by decide) h0.1 (by rw [pChunk_1]) (by rw [pChunk_1])
  rw [pChunk_1] at h1
  have h2 := walkPrimeChunk_sound lloFast lhiFast 1000 2001 (303, 130179364224, 623106752184, 591243989076) pCk_2 (by decide) (by decide) h1.1 (by rw [pChunk_2]) (by rw [pChunk_2])
  rw [pChunk_2] at h2
  have h3 := walkPrimeChunk_sound lloFast lhiFast 1000 3001 (430, 196782722124, 1015424174300, 967469106592) pCk_3 (by decide) (by decide) h2.1 (by rw [pChunk_3]) (by rw [pChunk_3])
  rw [pChunk_3] at h3
  have h4 := walkPrimeChunk_sound lloFast lhiFast 1000 4001 (550, 262465056052, 1430787756627, 1366579461273) pCk_4 (by decide) (by decide) h3.1 (by rw [pChunk_4]) (by rw [pChunk_4])
  rw [pChunk_4] at h4
  have h5 := walkPrimeChunk_sound lloFast lhiFast 1000 5001 (669, 329607312119, 1862881051458, 1782741374550) pCk_5 (by decide) (by decide) h4.1 (by rw [pChunk_5]) (by rw [pChunk_5])
  rw [pChunk_5] at h5
  have h6 := walkPrimeChunk_sound lloFast lhiFast 1000 6001 (783, 395478330674, 2308846533186, 2212614551678) pCk_6 (by decide) (by decide) h5.1 (by rw [pChunk_6]) (by rw [pChunk_6])
  rw [pChunk_6] at h6
  have h7 := walkPrimeChunk_sound lloFast lhiFast 1000 7001 (900, 464404524349, 2765813600476, 2653489314368) pCk_7 (by decide) (by decide) h6.1 (by rw [pChunk_7]) (by rw [pChunk_7])
  rw [pChunk_7] at h7
  have h8 := walkPrimeChunk_sound lloFast lhiFast 1000 8001 (1007, 528472891450, 3232585927075, 3104008413321) pCk_8 (by decide) (by decide) h7.1 (by rw [pChunk_8]) (by rw [pChunk_8])
  rw [pChunk_8] at h8
  have h9 := walkPrimeChunk_sound lloFast lhiFast 1000 9001 (1117, 595257971869, 3707350387932, 3562841492624) pCk_9 (by decide) (by decide) h8.1 (by rw [pChunk_9]) (by rw [pChunk_9])
  rw [pChunk_9] at h9
  have h10 := walkPrimeChunk_sound lloFast lhiFast 1000 10001 (1229, 664082548327, 4189706000656, 4029104800748) pCk_10 (by decide) (by decide) h9.1 (by rw [pChunk_10]) (by rw [pChunk_10])
  rw [pChunk_10] at h10
  have h11 := walkPrimeChunk_sound lloFast lhiFast 1000 11001 (1335, 729936740060, 4679252552988, 4502559048480) pCk_11 (by decide) (by decide) h10.1 (by rw [pChunk_11]) (by rw [pChunk_11])
  rw [pChunk_11] at h11
  have h12 := walkPrimeChunk_sound lloFast lhiFast 1000 12001 (1438, 794569440148, 5174744519046, 4981958709938) pCk_12 (by decide) (by decide) h11.1 (by rw [pChunk_12]) (by rw [pChunk_12])
  rw [pChunk_12] at h12
  have h13 := walkPrimeChunk_sound lloFast lhiFast 1000 13001 (1547, 863570889839, 5675591404788, 5466874214126) pCk_13 (by decide) (by decide) h12.1 (by rw [pChunk_13]) (by rw [pChunk_13])
  rw [pChunk_13] at h13
  have h14 := walkPrimeChunk_sound lloFast lhiFast 1000 14001 (1652, 930580915767, 6181738493610, 5956928998348) pCk_14 (by decide) (by decide) h13.1 (by rw [pChunk_14]) (by rw [pChunk_14])
  rw [pChunk_14] at h14
  have h15 := walkPrimeChunk_sound lloFast lhiFast 1000 15001 (1754, 996177354414, 6692579419051, 6451516696143) pCk_15 (by decide) (by decide) h14.1 (by rw [pChunk_15]) (by rw [pChunk_15])
  rw [pChunk_15] at h15
  have h16 := walkPrimeChunk_sound lloFast lhiFast 1000 16001 (1862, 1066102393398, 7207947175705, 6950631225151) pCk_16 (by decide) (by decide) h15.1 (by rw [pChunk_16]) (by rw [pChunk_16])
  rw [pChunk_16] at h16
  have h17 := walkPrimeChunk_sound lloFast lhiFast 1000 17001 (1960, 1129965819918, 7727360030231, 7454112698123) pCk_17 (by decide) (by decide) h16.1 (by rw [pChunk_17]) (by rw [pChunk_17])
  rw [pChunk_17] at h17
  have h18 := walkPrimeChunk_sound lloFast lhiFast 500 18001 (2064, 1198152137681, 8250713398795, 7961373762087) pCk_18 (by decide) (by decide) h17.1 (by rw [pChunk_18]) (by rw [pChunk_18])
  rw [pChunk_18] at h18
  simp only [List.mem_append, or_assoc] at hmem
  rcases hmem with hm0 | hm1 | hm2 | hm3 | hm4 | hm5 | hm6 | hm7 | hm8 | hm9 | hm10 | hm11 | hm12 | hm13 | hm14 | hm15 | hm16 | hm17 | hm18
  · exact (h0.2 _ hm0)
  · exact (h1.2 _ hm1)
  · exact (h2.2 _ hm2)
  · exact (h3.2 _ hm3)
  · exact (h4.2 _ hm4)
  · exact (h5.2 _ hm5)
  · exact (h6.2 _ hm6)
  · exact (h7.2 _ hm7)
  · exact (h8.2 _ hm8)
  · exact (h9.2 _ hm9)
  · exact (h10.2 _ hm10)
  · exact (h11.2 _ hm11)
  · exact (h12.2 _ hm12)
  · exact (h13.2 _ hm13)
  · exact (h14.2 _ hm14)
  · exact (h15.2 _ hm15)
  · exact (h16.2 _ hm16)
  · exact (h17.2 _ hm17)
  · exact (h18.2 _ hm18)


end ConsecutiveComposites
