"""The finite box by mechanism, and the packing values against two bounds.

Left: one rectangle per row of the coverage table of the manuscript, read
from numbers.json, over the spans (logarithmic) and the exponents in order.
Right: the packing values for three exponents, recomputed here from the
definition, with the count from non-negative combinations at exponent four
and the bound for B_3 sets at exponent four.  Every point is drawn at its
true coordinates on a plain logarithmic axis.  Where two or more series
have the same value, one shared marker is drawn there and a label names the
series that meet.  The vertical scale and the marker size are chosen so
that every two vertically adjacent markers at one abscissa are separated by
white space, which is measured on the exported PNG.
Writes box_coverage_and_packing.png and its receipt beside this script.
"""
# Standard Library
import hashlib
import json
import re
from collections import defaultdict
from math import comb
from pathlib import Path

# Third Party
import matplotlib

matplotlib.use('Agg')
import matplotlib.pyplot as plt  # noqa: E402
import numpy as np  # noqa: E402
from matplotlib.image import imread  # noqa: E402
from matplotlib.lines import Line2D  # noqa: E402
from matplotlib.markers import MarkerStyle  # noqa: E402
from matplotlib.patches import Patch, Rectangle  # noqa: E402
from matplotlib.text import Text  # noqa: E402

HERE = Path(__file__).resolve().parent
STEM = 'box_coverage_and_packing'
WIDTH, HEIGHT, DPI = 7.0, 4.8, 300
# Axes rectangles in figure fractions (left, bottom, width, height).  Both
# panels end 0.28 in below the top edge, leaving room for their titles; the
# left panel ends 1.33 in above the bottom edge, leaving room for its legend.
LEFT_BOX = (0.075, 1.33 / HEIGHT, 0.375, 1 - (1.33 + 0.28) / HEIGHT)
RIGHT_BOX = (0.575, 0.48 / HEIGHT, 0.415, 1 - (0.48 + 0.28) / HEIGHT)
# Top of the left legend, in inches below the left panel.
LEFT_LEGEND_DROP_IN = 0.52
YLIM = (0.88, 200)
# The three series' markers: solid, without an edge, so that their drawn
# height is MARKER_PT.  With about 123 pt per decade the closest pair, 9 and
# 10 at j = 5, has centres 5.7 pt apart.  Agg snaps markers to whole pixels,
# so the white space between two markers depends on where their centres
# fall on the pixel grid; it is measured on the PNG, not derived.
MARKER_PT = 3.4
LINE_PT = 1.0
# Least white space, in points at the size of the PNG, between every two
# vertically adjacent distinct markers at one abscissa (the star included).
CLEARANCE_PT = 1.5
SMALLEST_FONT_PT = 8
# Least distance, in points, between the right legend and any curve.
LEGEND_CLEARANCE_PT = 2.0
NUMBERS = 'numbers.json'  # holds the bodies of the coverage table

COLOURS = {
    'packing on 2 primes': '#8c8c8c',
    'active-set count': '#d98b2b',
    'residue sieve': '#b5507a',
    'certificate': '#7a5aa6',
    'Corollary P1': '#1b6f5a',
    'Lemma C4': '#2f5f9e',
}
# The table writes small numbers either as words or as numerals in math
# mode; both spellings name the same mechanism.
WORDS = {'two': '2'}
ROW = re.compile(
    r'^\$(?:q = (\d+)|(\d+) \\le q \\le (\d+))\$ & '
    r'\$(\d+) \\le k \\le (\d+)\$ & \$(\d+)\$ & ([^&]+?) & ', re.M)


def is_prime(n):
    return n > 1 and all(n % d for d in range(2, int(n**0.5) + 1))


def mechanism(cell):
    """The mechanism named by a table cell, in the legend's spelling."""
    words = cell.replace('$', '').split()
    out = ' '.join(WORDS.get(word, word) for word in words)
    if out not in COLOURS:
        raise SystemExit(f'no colour for the mechanism {cell!r}')
    return out


def table_rows(numbers=None):
    """(q_lo, q_hi, k_lo, k_hi, pairs, mechanism) for each table row."""
    numbers = numbers or HERE.parent / NUMBERS
    tables = json.loads(Path(numbers).read_text(encoding='utf-8'))['tables']
    text = tables['box_table_q4'] + '\n' + tables['box_table_qp']
    out = []
    for q, q_lo, q_hi, k_lo, k_hi, pairs, mech in ROW.findall(text):
        lo, hi = (int(q), int(q)) if q else (int(q_lo), int(q_hi))
        out.append((lo, hi, int(k_lo), int(k_hi), int(pairs),
                    mechanism(mech)))
    if len(out) != 15 or sum(row[4] for row in out) != 10658:
        raise SystemExit(f'{len(out)} coverage rows read from {numbers}')
    return out


def white_gap(image, lower, upper):
    """Smallest, over the three pixel columns at the common abscissa, of
    the longest run of white pixels between the marker at `lower` and the
    one at `upper`; both are pixel positions (column, row from the top)."""
    column, low_row = round(lower[0]), round(lower[1])
    high_row = round(upper[1])
    gaps = []
    for x in (column - 1, column, column + 1):
        white = (image[high_row:low_row + 1, x] > 0.985).all(axis=1)
        if white[0] or white[-1]:
            raise SystemExit('a marker centre is white')
        runs, run = [], 0
        for flag in white:
            if flag:
                run += 1
            elif run:
                runs.append(run)
                run = 0
        gaps.append(max(runs, default=0))
    return min(gaps)


def pos_ways(total, parts):
    """Ordered sums of `parts` positive integers equal to `total`."""
    if total == 0:
        return 1 if parts == 0 else 0
    return comb(total - 1, parts - 1) if parts else 0


def weak_ways(parts, total):
    """Ordered sums of `parts` non-negative integers equal to `total`."""
    if total == 0:
        return 1
    return comb(parts + total - 1, total) if parts else 0


def signed_count(n, up, down):
    return sum(comb(n, i) * pos_ways(up, i) * weak_ways(n - i, down)
               for i in range(n + 1))


def ball(ell, n, s):
    return sum(signed_count(n, up, up - s) for up in range(ell)
               if 0 <= up - s and 2 * up - s <= ell - 1)


def nu(ell, j):
    n = 0
    while max(ball(ell, n + 1, 0), ball(ell, n + 1, 1)) <= ell**j:
        n += 1
    return n


def plain_bound(ell, j):
    """Largest N with C(N + ell - 2, ell - 1) <= ell^j."""
    n = 0
    while comb(n + 1 + ell - 2, ell - 1) <= ell**j:
        n += 1
    return n


def draw_box(axis, rows):
    """The left panel: the coverage table as rectangles, and its legend."""
    exponents = [4] + [q for q in range(5, 110) if is_prime(q)]
    index = {q: i for i, q in enumerate(exponents)}
    for q_lo, q_hi, k_lo, k_hi, _, mech in rows:
        y0, y1 = index[q_lo], index[q_hi] + 1
        axis.add_patch(Rectangle((k_lo - 0.5, y0), k_hi - k_lo + 1, y1 - y0,
                                 facecolor=COLOURS[mech], edgecolor='white',
                                 lw=0.4))
    axis.set_xscale('log')
    axis.set_xlim(4.5, 2600)
    axis.set_ylim(0, len(exponents))
    # Labelled rows are at least two rows apart, so no two labels touch.
    ticks = [4, 7, 13, 31, 53, 79, 109]
    axis.set_yticks([index[q] + 0.5 for q in ticks])
    axis.set_yticklabels([str(q) for q in ticks])
    axis.set_xticks([5, 10, 30, 100, 318, 2184])
    axis.set_xticklabels(['5', '10', '30', '100', '318', '2184'])
    axis.minorticks_off()
    axis.set_xlabel('span $k$ (logarithmic scale)', fontsize=8.5)
    axis.set_ylabel('exponent $q$', fontsize=8.5)
    axis.set_title('The finite box, by mechanism', fontsize=9,
                   fontweight='bold', loc='left')
    axis.tick_params(labelsize=8)
    handles = [Patch(facecolor=c, edgecolor='none', label=name)
               for name, c in COLOURS.items()]
    drop = LEFT_LEGEND_DROP_IN / (LEFT_BOX[3] * HEIGHT)
    axis.legend(handles=handles, loc='upper left', fontsize=8, ncol=2,
                bbox_to_anchor=(-0.02, -drop), frameon=False,
                borderaxespad=0.0, handlelength=1.2, labelspacing=0.4,
                columnspacing=1.2)
    axis.annotate('bottom row:\nfourth powers', xy=(1500, 0.55),
                  xytext=(380, 9.5), fontsize=8, ha='left', va='center',
                  color='#333333',
                  arrowprops={'arrowstyle': '-', 'lw': 0.7,
                              'color': '#7a7a7a'})
    return [name for name in COLOURS]


def draw_packing(axis, js, styles, values, plain, b3):
    """The right panel.  Returns the plotted markers at each abscissa,
    as {value: marker name}, the shared points and the right legend."""
    names = {ell: rf'$\nu_{{{ell}}}$' for ell in styles}
    # Which series pass through each point.
    meet = defaultdict(list)
    for ell in styles:
        for j in js:
            meet[j, values[ell][j]].append(names[ell])
    for j in js:
        meet[j, plain[j]].append('no signs')
    for j, value in b3.items():
        meet[j, value].append('$B_3$ bound')
    shared = {point: who for point, who in meet.items() if len(who) > 1}

    # A point where all four curves meet gets a diamond; the point that
    # carries the B_3 bound gets a star.  The legend names both.
    every = {point for point, who in shared.items()
             if len(who) == len(styles) + 1 and '$B_3$ bound' not in who}
    bound = {point for point, who in shared.items() if '$B_3$ bound' in who}
    if set(shared) != every | bound:
        raise SystemExit('a shared point has no marker of its own')
    bound_names = sorted({w for point in bound for w in shared[point]
                          if w != '$B_3$ bound'})

    marks = defaultdict(dict)
    solid = {'ms': MARKER_PT, 'mew': 0}
    # Connecting lines thinner than the markers, so the shapes stand out.
    for ell, (colour, marker) in styles.items():
        axis.plot(js, values[ell], color=colour, lw=LINE_PT, zorder=2)
        alone = [j for j in js if (j, values[ell][j]) not in shared]
        axis.plot(alone, [values[ell][j] for j in alone], color=colour,
                  marker=marker, ls='none', zorder=3, **solid)
        for j in alone:
            marks[j][values[ell][j]] = f'nu_{ell}'
    axis.plot(js, plain, color='#8c8c8c', lw=LINE_PT, ls='--', zorder=1)
    diamond = {'marker': 'D', 'ms': 5.2, 'mfc': 'white', 'mec': '#1c1c1c',
               'mew': 1.1, 'ls': 'none'}
    # The star keeps its size and rounded outline joins; its clearance from
    # the marker of nu_4(3) = 5 is measured with all the other pairs.
    star = {'marker': MarkerStyle('*', joinstyle='round'), 'ms': 6.0,
            'mfc': '#f2b94b', 'mec': '#1c1c1c', 'mew': 0.6, 'ls': 'none'}
    for points, style, name in ((every, diamond, 'diamond'),
                                (bound, star, 'star')):
        axis.plot([j for j, _ in points], [v for _, v in points], zorder=4,
                  **style)
        for j, value in points:
            marks[j][value] = name

    axis.set_yscale('log')
    axis.set_xlim(-0.4, 10.4)
    axis.set_yticks([1, 2, 5, 10, 20, 50, 100, 200])
    axis.set_yticklabels(['1', '2', '5', '10', '20', '50', '100', '200'])
    axis.set_ylim(*YLIM)  # after the ticks, which would widen the view
    axis.minorticks_off()
    axis.set_xticks(js)
    axis.set_xlabel('number $j$ of primes in $S$', fontsize=8.5)
    axis.set_ylabel('largest number of members', fontsize=8.5)
    axis.set_title('Packing values', fontsize=9, fontweight='bold',
                   loc='left')
    axis.tick_params(labelsize=8)
    handles = [Line2D([], [], color=c, marker=m, lw=LINE_PT,
                      label=rf'$\nu_{{{ell}}}(j)$', **solid)
               for ell, (c, m) in styles.items()]
    handles += [
        Line2D([], [], color='#8c8c8c', lw=LINE_PT, ls='--',
               label='no signs, $\\ell = 4$'),
        Line2D([], [], label='all four curves equal', **diamond),
        Line2D([], [], label=' = '.join(bound_names)
               + ' = $B_3$ bound ($\\ell = 4$)', **star),
    ]
    legend = axis.legend(handles=handles, loc='upper left', fontsize=8,
                         frameon=False, bbox_to_anchor=(0.0, 1.0),
                         borderaxespad=0.3, handlelength=1.6,
                         handletextpad=0.5, labelspacing=0.3)
    return marks, shared, legend


def smallest_font(fig):
    """Smallest font size, in points, of any visible text in `fig`."""
    return min(t.get_fontsize() for t in fig.findobj(Text)
               if t.get_visible() and t.get_text().strip())


def check_texts_inside(fig):
    """Fail if a visible text reaches past an edge of the figure."""
    renderer = fig.canvas.get_renderer()
    edge = fig.bbox
    for t in fig.findobj(Text):
        if not (t.get_visible() and t.get_text().strip()):
            continue
        box = t.get_window_extent(renderer)
        if (box.x0 < edge.x0 or box.y0 < edge.y0 or box.x1 > edge.x1
                or box.y1 > edge.y1):
            raise SystemExit(f'text clipped by the figure: {t.get_text()!r}')


def legend_clearance(fig, axis, legend):
    """Least distance, in points, from the legend's box to any curve,
    with each curve sampled densely along its straight display segments."""
    box = legend.get_window_extent(fig.canvas.get_renderer())
    least = np.inf
    for line in axis.lines:
        if line.get_linestyle() in ('None', 'none', ' ', ''):
            continue
        points = axis.transData.transform(line.get_xydata())
        for a, b in zip(points[:-1], points[1:]):
            for t in np.linspace(0, 1, 200):
                x, y = a + t * (b - a)
                dx = max(box.x0 - x, 0, x - box.x1)
                dy = max(box.y0 - y, 0, y - box.y1)
                least = min(least, np.hypot(dx, dy))
    return least * 72 / fig.dpi


def init_pixel(fig, axis):
    """Map data coordinates of `axis` to PNG pixel indices (column, row
    from the top; integer values are pixel centres)."""
    scale = DPI / fig.dpi
    rows_px = round(HEIGHT * DPI)

    def pixel(j, value):
        x, y = axis.transData.transform((j, value))
        return x * scale - 0.5, rows_px - y * scale - 0.5
    return pixel


def clearances(png, marks, pixel):
    """(j, lower, upper, white pixels, points) for every two vertically
    adjacent distinct marker values at each abscissa; `lower` and `upper`
    are (value, marker name)."""
    image = imread(png)[:, :, :3]
    out = []
    for j in sorted(marks):
        column = sorted(marks[j])
        for lower, upper in zip(column[:-1], column[1:]):
            gap = white_gap(image, pixel(j, lower), pixel(j, upper))
            out.append((j, (lower, marks[j][lower]),
                        (upper, marks[j][upper]), gap, gap * 72 / DPI))
    return out


def geometry_lines(fig, axis, marks, pixel):
    """Receipt lines that let an independent check find every marker."""
    rows_px = round(HEIGHT * DPI)
    box = axis.get_window_extent()
    lines = [
        f'right_axes_px: left {box.x0:.3f} right {box.x1:.3f} '
        f'top {rows_px - box.y1:.3f} bottom {rows_px - box.y0:.3f}',
        'right_xlim: {:g} {:g}'.format(*axis.get_xlim()),
        'right_ylim_log: {:g} {:g}'.format(*axis.get_ylim()),
    ]
    for j in sorted(marks):
        for value in sorted(marks[j]):
            col, row = pixel(j, value)
            lines.append(f'marker_px: j {j} value {value} '
                         f'{marks[j][value]} column {col:.2f} '
                         f'row {row:.2f}')
    return lines


def main():
    plt.rcParams['font.family'] = 'DejaVu Sans'
    plt.rcParams['mathtext.fontset'] = 'dejavusans'
    plt.rcParams['font.size'] = 8
    fig = plt.figure(figsize=(WIDTH, HEIGHT), dpi=DPI)
    left = fig.add_axes(LEFT_BOX)
    right = fig.add_axes(RIGHT_BOX)

    rows = table_rows()
    left_labels = draw_box(left, rows)
    js = list(range(0, 11))
    styles = {4: ('#1b6f5a', 'o'), 5: ('#2f5f9e', 's'), 7: ('#b5507a', '^')}
    values = {ell: [nu(ell, j) for j in js] for ell in styles}
    plain = [plain_bound(4, j) for j in js]
    b3 = {3: 4}  # Theorem on B_3 sets: at most four members on three primes
    marks, shared, legend = draw_packing(right, js, styles, values, plain,
                                         b3)
    for axis in (left, right):
        for side in ('top', 'right'):
            axis.spines[side].set_visible(False)

    png = HERE / f'{STEM}.png'
    fig.savefig(png, dpi=DPI, facecolor='white')
    font = smallest_font(fig)
    if font < SMALLEST_FONT_PT:
        raise SystemExit(f'a label is smaller than {SMALLEST_FONT_PT} pt')
    check_texts_inside(fig)
    legend_gap = legend_clearance(fig, right, legend)
    if legend_gap < LEGEND_CLEARANCE_PT:
        raise SystemExit(f'right legend {legend_gap:.2f} pt from a curve')
    pixel = init_pixel(fig, right)
    pairs = clearances(png, marks, pixel)
    geometry = geometry_lines(fig, right, marks, pixel)
    plt.close(fig)
    low = [p for p in pairs if p[4] < CLEARANCE_PT]
    if low:
        raise SystemExit(f'markers too close: {low}')
    plotted = sum(len(v) for v in values.values()) + len(plain)
    digest = hashlib.sha256(png.read_bytes()).hexdigest()
    lines = [
        f'figure: {STEM}',
        f'script: make_{STEM}.py',
        f'size_in: {WIDTH} x {HEIGHT}',
        f'dpi: {DPI}',
        f'png_px: {round(WIDTH * DPI)} x {round(HEIGHT * DPI)}',
        f'smallest_font_pt: {font:g}',
        f'table_rows_read: {len(rows)}',
        f'pairs_drawn: {sum(r[4] for r in rows)}',
    ]
    lines += [f'row: q {a}..{b} k {c}..{d} pairs {n} {m}'
              for a, b, c, d, n, m in rows]
    lines += ['left_legend: ' + ' | '.join(left_labels)]
    lines += [f'nu_{ell}: ' + ' '.join(map(str, values[ell]))
              for ell in styles]
    lines += ['no_signs_4: ' + ' '.join(map(str, plain))]
    lines += [f'plotted_values: {plotted}']
    lines += [f'b3_bound_4: j {j} value {value}' for j, value in b3.items()]
    lines += [f'shared_marker: j {j} value {value}: ' + ', '.join(
        w.replace('$', '').replace('\\nu_', 'nu_') for w in who)
              for (j, value), who in sorted(shared.items())]
    lines += [f'series_marker_pt: {MARKER_PT} (edge 0)',
              f'right_legend_clearance_pt: {legend_gap:.2f} (least allowed '
              f'{LEGEND_CLEARANCE_PT})']
    lines += geometry
    lines += [f'marker_clearance: j {j} lower {lo[0]} ({lo[1]}) upper '
              f'{hi[0]} ({hi[1]}): {gap} white pixels = {pt:.2f} pt '
              f'(least allowed {CLEARANCE_PT} pt)'
              for j, lo, hi, gap, pt in pairs]
    lines += [f'png_sha256: {digest}']
    (HERE / f'{STEM}.out').write_text('\n'.join(lines) + '\n')
    print('\n'.join(lines))


if __name__ == '__main__':
    main()
