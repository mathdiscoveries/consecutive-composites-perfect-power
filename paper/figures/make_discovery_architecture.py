"""Discovery and proof architecture: what was found, how, and how proved.

Three columns by four rows, drawn at print size (7.0 in by 4.74 in).  Each
row is one result; the right column tags its proof tier.  Where the
manuscript is present, the number of the finite-box theorem is checked
against it.  Writes
discovery_architecture.png and the receipt discovery_architecture.out.
"""
# Standard Library
import hashlib
import re
from pathlib import Path

# Third Party
import matplotlib

matplotlib.use('Agg')
import matplotlib.pyplot as plt  # noqa: E402
from matplotlib.patches import FancyArrowPatch, Rectangle  # noqa: E402

HERE = Path(__file__).resolve().parent
STEM = 'discovery_architecture'
WIDTH, HEIGHT, DPI = 7.0, 4.74, 300
TEX = 'hughes-consecutive-composites-perfect-power-draft6.tex'
NUMBERED = ('theorem', 'proposition', 'lemma', 'corollary', 'definition',
            'conjecture')

LEAN = '#1b6f5a'
REPLAYED = '#2f5f9e'
ARCHIVED = '#7a5aa6'
OPEN = '#6b6b6b'
INK = '#1c1c1c'
RULE = '#c8c8c8'

COLUMNS = [
    (0.06, 2.30, 'What was found'),
    (2.54, 1.92, 'How it was found'),
    (4.64, 2.30, 'How each part is proved'),
]



def statement_number(label):
    """Printed number of the statement that carries `label`: the numbered
    statements of the manuscript share one counter."""
    text = (HERE.parent / TEX).read_text(encoding='utf-8')
    head = text[:text.index(r'\label{' + label + '}')]
    return len(re.findall(r'\\begin\{(?:' + '|'.join(NUMBERED) + r')\}',
                          head))


BOX = 5  # printed number of the finite-box theorem
if (HERE.parent / TEX).exists() and statement_number('thm:box') != BOX:
    raise SystemExit('the finite-box theorem has another number')

# Each row: found, how found, list of (tier colour, tier name, lines).
ROWS = [
    (r'The only triple $(a, b, \ell)$ with' '\n'
     r'exponent $\ell$ at least 3 is $(4, 9, 3)$:' '\n'
     r'$4\cdot 6\cdot 8\cdot 9 = 12^3$',
     'Exact enumeration of small\nblocks, then a split by\nspan and exponent',
     [(LEAN, 'Lean kernel',
       ['reduction & all (H1)\u2013(H5);', 'no external certificates']),
      (REPLAYED, 'Cited inputs',
       ['7 published theorems', '(AtomicLiteratureHyp)'])]),
    (r'No $q$-th power from a window of' '\n'
     r'span $k$ that starts above $k^q$, with' '\n'
     'rough integers deleted, for the\n'
     rf'pairs $(q, k)$ of Theorem {BOX}',
     'Classes of prime exponents;\ncounting, certificates and\n'
     'a residue sieve',
     [(LEAN, 'Lean kernel', ['finite box, no hypothesis'])]),
    ('A packing bound from signed\ncombinations; '
     r'$B_3$ sets in $(\mathbb{Z}/4\mathbb{Z})^3$' '\n'
     'have at most four elements',
     'Signed sums of classes;\na pigeonhole argument\non doubled elements',
     [(LEAN, 'Lean kernel',
       ['packing bound; ' r'$B_3$ bound;',
        r'counterexample in $\mathbb{Z}/13\mathbb{Z}$'])]),
    ('A square from six composites:\n'
     r'$14\cdot 15\cdot 16\cdot 18\cdot 20\cdot 21 = 5040^2$',
     'The same enumeration',
     [(LEAN, 'Lean kernel', ['the identity itself']),
      (OPEN, 'Unsettled',
       ['whether it is the only square;', 'windows of every span'])]),
]

ROW_TOP = 4.24
ROW_HEIGHTS = [1.36, 0.92, 0.92, 1.04]
LINE = 0.165
GAP = 0.07


def cell(ax, x, y, w, h, shade):
    ax.add_patch(Rectangle((x, y - h), w, h, facecolor=shade,
                           edgecolor=RULE, lw=0.7))


def tier_entry(ax, x, top, colour, name, texts):
    """A flat tag with no outline, then the plain description lines."""
    y = top - LINE / 2
    ax.add_patch(Rectangle((x + 0.08, y - 0.07), 0.07, 0.14,
                           facecolor=colour, edgecolor='none'))
    ax.text(x + 0.21, y, name, fontsize=8, fontweight='bold', color=colour,
            va='center')
    for i, text in enumerate(texts, start=1):
        ax.text(x + 0.21, y - i * LINE, text, fontsize=8, color=INK,
                va='center')


def main():
    plt.rcParams['font.family'] = 'DejaVu Sans'
    plt.rcParams['mathtext.fontset'] = 'dejavusans'
    fig = plt.figure(figsize=(WIDTH, HEIGHT), dpi=DPI)
    ax = fig.add_axes([0, 0, 1, 1])
    ax.set_xlim(0, WIDTH)
    ax.set_ylim(0, HEIGHT)
    ax.axis('off')

    for x, w, title in COLUMNS:
        ax.add_patch(Rectangle((x, ROW_TOP + 0.08), w, 0.34,
                               facecolor='#2b2b2b', edgecolor='none'))
        ax.text(x + w / 2, ROW_TOP + 0.25, title, ha='center', va='center',
                fontsize=9.5, fontweight='bold', color='white')

    top = ROW_TOP
    tags = []
    for (found, how, tiers), height in zip(ROWS, ROW_HEIGHTS):
        shade = '#f7f7f7'
        for x, w, _ in COLUMNS:
            cell(ax, x, top, w, height - 0.08, shade)
        mid = top - (height - 0.08) / 2
        ax.text(COLUMNS[0][0] + 0.10, mid, found, fontsize=8, color=INK,
                va='center', linespacing=1.45)
        ax.text(COLUMNS[1][0] + 0.10, mid, how, fontsize=8, color=INK,
                va='center', linespacing=1.45)
        for x0, x1 in ((COLUMNS[0][0] + COLUMNS[0][1], COLUMNS[1][0]),
                       (COLUMNS[1][0] + COLUMNS[1][1], COLUMNS[2][0])):
            ax.add_patch(FancyArrowPatch((x0 + 0.005, mid), (x1 - 0.005, mid),
                                         arrowstyle='-|>', mutation_scale=9,
                                         lw=1.0, color='#7a7a7a'))
        # Stack the tier entries, centred in the cell.
        heights = [(1 + len(texts)) * LINE for _, _, texts in tiers]
        y = mid + (sum(heights) + GAP * (len(tiers) - 1)) / 2
        for (colour, name, texts), used in zip(tiers, heights):
            tier_entry(ax, COLUMNS[2][0], y, colour, name, texts)
            tags.append(name)
            y -= used + GAP
        top -= height

    png = HERE / f'{STEM}.png'
    fig.savefig(png, dpi=DPI, facecolor='white')
    plt.close(fig)
    digest = hashlib.sha256(png.read_bytes()).hexdigest()
    lines = [
        f'figure: {STEM}',
        f'script: make_{STEM}.py',
        f'size_in: {WIDTH} x {HEIGHT}',
        f'dpi: {DPI}',
        'smallest_font_pt: 8',
        f'finite_box_theorem_number: {BOX}',
        'columns: ' + ' | '.join(title for _, _, title in COLUMNS),
        f'rows: {len(ROWS)}',
        'tier_tags: ' + ', '.join(tags),
        f'png_sha256: {digest}',
    ]
    (HERE / f'{STEM}.out').write_text('\n'.join(lines) + '\n')
    print('\n'.join(lines))


if __name__ == '__main__':
    main()
