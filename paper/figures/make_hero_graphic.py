"""Page-1 banner: the two blocks, the classification and the proof tiers.

Drawn at its printed size.  The manuscript places the banner at 0.96 of the
line width of the page-1 stage, which is 468.9515 PDF points (6.5132 in), so
the canvas is 6.513 in wide and a label of n points here prints at n points.
The smallest label is 8.2 pt.  Writes hero_graphic.png and the receipt
hero_graphic.out beside this script.
"""
# Standard Library
import hashlib
from pathlib import Path

# Third Party
import matplotlib

matplotlib.use('Agg')
import matplotlib.pyplot as plt  # noqa: E402
from matplotlib.patches import FancyArrowPatch, Rectangle  # noqa: E402
from matplotlib.text import Text  # noqa: E402

HERE = Path(__file__).resolve().parent
STEM = 'hero_graphic'
PLACED_PT = 468.9515  # width of the banner on page 1, in PDF points
WIDTH, HEIGHT, DPI = 6.513, 1.56, 300
SMALL, BODY, HEAD = 8.2, 8.6, 9.2

LEAN = '#1b6f5a'
WRITTEN = '#2f5f9e'
OPEN = '#6b6b6b'
SQUARE = '#c9861a'
SQUARE_INK = '#8a5a00'
INK = '#1c1c1c'
PALE = '#e4e4e4'


def is_prime(n):
    return n > 1 and all(n % d for d in range(2, int(n**0.5) + 1))


def bracket(ax, x0, x1, y, colour):
    """A square bracket opening downwards over the cells from x0 to x1."""
    ax.plot([x0, x0, x1, x1], [y - 0.05, y, y, y - 0.05], color=colour,
            lw=1.3, solid_capstyle='butt')


def draw_strip(ax, lo, hi, x0, y0, cell):
    """One cell per integer; composites filled, primes left blank."""
    for n in range(lo, hi + 1):
        x = x0 + (n - lo) * cell
        if is_prime(n):
            face, ink, edge = 'white', '#8a8a8a', '#c2c2c2'
        elif 4 <= n <= 9:
            face, ink, edge = LEAN, 'white', LEAN
        elif 14 <= n <= 21:
            face, ink, edge = SQUARE, 'white', SQUARE
        else:
            face, ink, edge = PALE, INK, '#bdbdbd'
        ax.add_patch(Rectangle((x + 0.008, y0), cell - 0.016, 0.25,
                               facecolor=face, edgecolor=edge, lw=0.7))
        ax.text(x + cell / 2, y0 + 0.125, str(n), ha='center', va='center',
                fontsize=SMALL, color=ink)


def arrow(ax, x0, x1, y):
    ax.add_patch(FancyArrowPatch((x0, y), (x1, y), arrowstyle='-|>',
                                 mutation_scale=9, lw=1.0, color='#7a7a7a'))


def smallest_label(fig):
    """Smallest font size, in points, of the labels that are drawn."""
    return min(t.get_fontsize() for t in fig.findobj(Text)
               if t.get_text().strip())


def main():
    plt.rcParams['font.family'] = 'DejaVu Sans'
    plt.rcParams['mathtext.fontset'] = 'dejavusans'
    fig = plt.figure(figsize=(WIDTH, HEIGHT), dpi=DPI)
    ax = fig.add_axes([0, 0, 1, 1])
    ax.set_xlim(0, WIDTH)
    ax.set_ylim(0, HEIGHT)
    ax.axis('off')

    # Panel 1: the strip of integers from 4 to 21.
    lo, hi, x0, cell, y0 = 4, 21, 0.05, 0.181, 0.60
    ax.text(x0, 1.42, 'Consecutive composites, primes skipped',
            fontsize=HEAD, fontweight='bold', color=INK, va='center')
    draw_strip(ax, lo, hi, x0, y0, cell)
    cube_l, cube_r = x0, x0 + 6 * cell
    sq_l, sq_r = x0 + 10 * cell, x0 + 18 * cell
    bracket(ax, cube_l + 0.01, cube_r - 0.01, y0 + 0.35, LEAN)
    bracket(ax, sq_l + 0.01, sq_r - 0.01, y0 + 0.35, SQUARE)
    ax.text((cube_l + cube_r) / 2, y0 + 0.49,
            r'$4\cdot 6\cdot 8\cdot 9 = 12^3$', ha='center', va='center',
            fontsize=HEAD, color=LEAN)
    ax.text(sq_r, y0 + 0.49,
            r'$14\cdot 15\cdot 16\cdot 18\cdot 20\cdot 21 = 5040^2$',
            ha='right', va='center', fontsize=BODY, color=SQUARE_INK)
    ax.text((cube_l + cube_r) / 2, y0 - 0.16, 'a perfect cube', ha='center',
            va='center', fontsize=SMALL, color=LEAN)
    ax.text((sq_l + sq_r) / 2, y0 - 0.16, 'a perfect square', ha='center',
            va='center', fontsize=SMALL, color=SQUARE_INK)
    ax.text(x0, 0.15, 'filled: composite    blank: prime', fontsize=SMALL,
            color='#555555', va='center')

    # Panel 2: the classification.
    bx, bw = 3.56, 1.33
    ax.add_patch(Rectangle((bx, 0.07), bw, 1.42, facecolor='#f1f7f5',
                           edgecolor=LEAN, lw=1.0))
    ax.text(bx + bw / 2, 1.31, 'Classification', ha='center', va='center',
            fontsize=HEAD, fontweight='bold', color=INK)
    for i, line in enumerate(['the only power with', 'exponent three',
                              'or more is']):
        ax.text(bx + bw / 2, 1.07 - 0.165 * i, line, ha='center',
                va='center', fontsize=SMALL, color=INK)
    ax.text(bx + bw / 2, 0.42, r'$4\cdot 6\cdot 8\cdot 9 = 12^3$',
            ha='center', va='center', fontsize=9.6, color=LEAN)
    ax.text(bx + bw / 2, 0.20, 'a cube', ha='center', va='center',
            fontsize=SMALL, color=LEAN)
    arrow(ax, 3.36, 3.54, 0.78)

    # Panel 3: how each part is proved.
    px = 5.09
    arrow(ax, 4.91, 5.07, 0.78)
    ax.text(px, 1.42, 'How it is proved', fontsize=HEAD, fontweight='bold',
            color=INK, va='center')
    rows = [
        (LEAN, 'Lean kernel', '4 of 7, 3 conditional'),
        (WRITTEN, 'Cited inputs', '7 published theorems'),
        (OPEN, 'Unsettled', 'the only square?'),
    ]
    for i, (colour, head, body) in enumerate(rows):
        y = 1.13 - i * 0.38
        ax.add_patch(Rectangle((px, y - 0.05), 0.09, 0.10, facecolor=colour,
                               edgecolor='none'))
        ax.text(px + 0.14, y, head, fontsize=BODY, fontweight='bold',
                color=colour, va='center')
        ax.text(px + 0.14, y - 0.165, body, fontsize=SMALL, color=INK,
                va='center')

    smallest = smallest_label(fig)
    printed = smallest * PLACED_PT / (WIDTH * 72)
    if printed < 8:
        raise SystemExit(f'smallest label prints at {printed:.3f} pt')
    png = HERE / f'{STEM}.png'
    fig.savefig(png, dpi=DPI, facecolor='white')
    plt.close(fig)
    digest = hashlib.sha256(png.read_bytes()).hexdigest()
    lines = [
        f'figure: {STEM}',
        f'script: make_{STEM}.py',
        f'size_in: {WIDTH} x {HEIGHT}',
        f'dpi: {DPI}',
        f'aspect: {WIDTH / HEIGHT:.3f}',
        f'placed_width_pdf_pt: {PLACED_PT}',
        f'print_scale: {PLACED_PT / (WIDTH * 72):.5f}',
        f'smallest_font_design_pt: {smallest:g}',
        f'smallest_font_printed_pt: {printed:.3f}',
        f'integers_drawn: {lo}..{hi}',
        'primes_drawn: ' + ' '.join(str(n) for n in range(lo, hi + 1)
                                    if is_prime(n)),
        'cube_block: 4 6 8 9, product ' + str(4 * 6 * 8 * 9),
        'square_block: 14 15 16 18 20 21, product '
        + str(14 * 15 * 16 * 18 * 20 * 21),
        f'png_sha256: {digest}',
    ]
    (HERE / f'{STEM}.out').write_text('\n'.join(lines) + '\n')
    print('\n'.join(lines))


if __name__ == '__main__':
    main()
