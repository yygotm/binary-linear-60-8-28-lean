"""Exact checks for the nonexistence of a binary linear [60,8,>=28] code.

Run with python -I -B verify.py. The checks use integer weight counts, aggregate Walsh counts,
and the MacWilliams transform of coordinate blocks.
"""
from functools import cache
from itertools import combinations_with_replacement, product
from math import comb, prod


@cache
def krawtchouk_row(n, weight):
    return tuple(
        sum(
            (-1) ** overlap * comb(weight, overlap) * comb(n - weight, degree - overlap)
            for overlap in range(max(0, degree - n + weight), min(weight, degree) + 1)
        )
        for degree in range(n + 1)
    )


def column_moments(n, dimension, lines, duplicates=0):
    """Power moments (1) and Appendix A; multiplicities are at most two."""
    return (
        1 << dimension,
        (1 << (dimension - 1)) * n,
        (1 << (dimension - 2)) * (n * (n + 1) + 2 * duplicates),
        (1 << (dimension - 3)) * (n * n * (n + 3) + 6 * n * duplicates - 6 * lines),
    )


def shifted_moment(moments, shift, scale, power):
    numerator = sum(
        comb(power, j) * (-shift) ** (power - j) * moments[j]
        for j in range(power + 1)
    )
    numerator -= (-shift) ** power
    quotient, remainder = divmod(numerator, scale ** power)
    assert remainder == 0
    return quotient


def local_moments(n, minimum, scale, tau, lines, residual_lines, *, dimension=8,
                  duplicates=0, residual_duplicates=0):
    distinguished_weight = minimum + scale * tau
    residual_length = n - distinguished_weight
    original = column_moments(n, dimension, lines, duplicates)
    residual = column_moments(residual_length, dimension - 1, residual_lines, residual_duplicates)

    def difference(power):
        # In a nontrivial pair t_x + t_y = (2*b + w(c) - 2*d)/scale.
        shift = 2 * minimum - distinguished_weight
        residual_numerator = sum(
            comb(power, j) * (-shift) ** (power - j) * 2 ** j * residual[j]
            for j in range(power + 1)
        ) - (-shift) ** power
        quotient, remainder = divmod(residual_numerator, scale ** power)
        assert remainder == 0
        return quotient - shifted_moment(original, minimum, scale, power) + tau ** power

    second, third = difference(2), difference(3)
    assert second % 2 == third % 3 == 0
    return second // 2, third // 3


def check_moments():
    for lines, residual_lines in ((0, 0), (19, 3), (22, 7)):
        moments = column_moments(60, 8, lines)
        assert tuple(shifted_moment(moments, 28, 4, j) for j in (1, 2, 3)) == (
            135, 255, 735 - 3 * lines
        )
        for tau in range(9):
            assert local_moments(60, 28, 4, tau, lines, residual_lines) == (
                40 - 9 * tau,
                7 * tau**2 - 81 * tau + 168 + lines - 4 * residual_lines,
            )


def positive_pairs(types, budget, start=0):
    """Enumerate multisets of strictly positive pair types with sum of products budget."""
    if budget == 0:
        yield ()
        return
    for index in range(start, len(types)):
        u, v = types[index]
        if u * v <= budget:
            for tail in positive_pairs(types, budget - u * v, index):
                yield ((u, v),) + tail


def complete_pairs(a, tau, positive):
    remaining = a.copy()
    remaining[tau] -= 1
    for u, v in positive:
        remaining[u] -= 1
        remaining[v] -= 1
    if min(remaining) < 0:
        return None
    zero_pairs = [(0, v) for v in range(1, 5) for _ in range(remaining[v])]
    zeroes = remaining[0] - len(zero_pairs)
    if zeroes < 0 or zeroes % 2:
        return None
    return positive + tuple(zero_pairs) + ((0, 0),) * (zeroes // 2)


def split_distribution(tau, pairs):
    """Return nonzero entries of the two-block weight distribution."""
    distinguished_weight = 28 + 4 * tau
    counts = {(0, 0): 1, (distinguished_weight, 0): 1}
    for u, v in pairs:
        outside = 28 + 2 * (u + v) - distinguished_weight // 2
        for t in (u, v):
            inside = 28 + 4 * t - outside
            key = (inside, outside)
            counts[key] = counts.get(key, 0) + 1
    assert sum(counts.values()) == 256
    return counts


def split_macwilliams(tau, pairs):
    residual_zeroes = 1 + sum(
        (28 + 2 * (u + v) - (28 + 4 * tau) // 2) % 4 == 0 for u, v in pairs
    )
    if residual_zeroes not in (32, 48, 56, 64, 72, 80, 96, 128):
        return False
    distribution = split_distribution(tau, pairs)
    n1 = 28 + 4 * tau
    n2 = 60 - n1
    by_rows = []
    for (inside, outside), count in distribution.items():
        if not (0 <= inside <= n1 and 0 <= outside <= n2):
            return False
        by_rows.append((krawtchouk_row(n1, inside), krawtchouk_row(n2, outside), count))
    for i in range(n1 + 1):
        for j in range(n2 + 1):
            total = sum(ki[i] * kj[j] * count for ki, kj, count in by_rows)
            if total % 256 or total < 0:
                return False
            if i + j in (1, 2) and total:
                return False
            if (i, j) == (0, 3) and total:
                return False
    return True


def global_macwilliams(a):
    distribution = [(0, 1)] + [(28 + 4 * t, count) for t, count in enumerate(a) if count]
    rows = [(krawtchouk_row(60, weight), count) for weight, count in distribution]
    return all(
        total >= 0 and total % 256 == 0
        for total in (sum(row[j] * count for row, count in rows) for j in range(61))
    )


def weight_distributions60():
    # Cubic indicator of weights 0 mod 8 has at least 32 ones.
    # It has 16 + 4*A40 + 8*A44 ones.
    candidates = []
    for a4 in range(11):
        for a3 in range(21):
            a = [180 - a3 - 3 * a4, 15 + 3 * a3 + 8 * a4, 60 - 3 * a3 - 6 * a4, a3, a4]
            if min(a) >= 0 and a3 + 2 * a4 >= 4 and global_macwilliams(a):
                candidates.append(a)
    return candidates


def check_60():
    weights = weight_distributions60()
    admissible = {}
    types = tuple(combinations_with_replacement(range(1, 5), 2))
    for tau in (3, 4):
        for positive in positive_pairs(types, 40 - 9 * tau):
            cubic = sum(u * v * (u + v) for u, v in positive)
            for a in weights:
                if not a[tau]:
                    continue
                key = (a[3], a[4])
                if tau in admissible.get(key, ()):
                    continue
                lines = 80 - 2 * a[3] - 8 * a[4]
                if cubic != 7 * tau**2 - 81 * tau + 168 + lines:
                    continue
                pairs = complete_pairs(a, tau, positive)
                if pairs is not None and split_macwilliams(tau, pairs):
                    admissible.setdefault(key, set()).add(tau)
    survivors = []
    for (a3, a4), checked in sorted(admissible.items()):
        if (not a3 or 3 in checked) and (not a4 or 4 in checked):
            survivors.append((a3, a4))
    print("Global and two-block distribution counts:", len(weights), len(survivors))
    assert (len(weights), len(survivors)) == (115, 21)
    return survivors


def short_distribution(words, excess):
    """Count words of each t in {0,...,4}, with specified size and first moment."""
    for a4 in range(excess // 4 + 1):
        for a3 in range((excess - 4 * a4) // 3 + 1):
            for a2 in range((excess - 4 * a4 - 3 * a3) // 2 + 1):
                a1 = excess - 4 * a4 - 3 * a3 - 2 * a2
                a0 = words - a1 - a2 - a3 - a4
                if a0 >= 0:
                    yield (a0, a1, a2, a3, a4)


def block_distribution(pairs, triple, one):
    """Weights on the common coordinate, the three pairs, and the other 53."""
    p_zero = ((0, 0, 0), (0, 0, 2), (0, 2, 0), (2, 0, 0),
              (0, 2, 2), (2, 0, 2), (2, 2, 0), (2, 2, 2))
    core = (14, 1, 0, 0, 0)
    low = (14, 2, 0, 0, 0)
    counts = [((0, 0, 0, 0, 0), 1)]
    for pattern, dist in zip(p_zero, (core, low, low, low, *pairs, triple)):
        for t, count in enumerate(dist):
            if count:
                counts.append(((0, *pattern, 28 + 4 * t - sum(pattern)), count))
    for t, count in enumerate(one):
        if count:
            counts.append(((1, 1, 1, 1, 24 + 4 * t), count))
    assert sum(one) == 128
    assert sum(count for _, count in counts) == 256
    return counts


SMALL_BLOCKS = (1, 2, 2, 2)


@cache
def small_indices(blocks):
    return tuple(product(*(range(n + 1) for n in blocks)))


@cache
def small_transform(blocks, pattern):
    rows = [krawtchouk_row(n, weight) for n, weight in zip(blocks, pattern)]
    return tuple(prod(row[j] for row, j in zip(rows, index)) for index in small_indices(blocks))


@cache
def small_degrees(blocks):
    return tuple(sum(index) for index in small_indices(blocks))


def star_macwilliams(distribution, blocks=SMALL_BLOCKS):
    outside_length = 60 - sum(blocks)
    columns = []
    for (*pattern, outside), count in distribution:
        columns.append((small_transform(blocks, tuple(pattern)), krawtchouk_row(outside_length, outside), count))
    for j in range(outside_length + 1):
        small_parts = [(row, out_row[j] * count) for row, out_row, count in columns]
        for i, small_degree in enumerate(small_degrees(blocks)):
            total = sum(row[i] * value for row, value in small_parts)
            if total < 0 or total % 256:
                return False
            if small_degree + j in (1, 2) and total:
                return False
    return True


def check_three_lines(candidates):
    # Seven coordinates on the concurrent lines. Three low cosets have
    # sum of t equal to 2 and Walsh support a hyperplane in four variables.
    # Each medium coset in the p=0 half lies in the kernel of a line.
    low_types = tuple((6 + e, 10 - 2 * e, e, 0, 0) for e in (0, 1, 2, 4))
    pair_types = combinations_with_replacement(low_types, 3)
    triples = tuple(short_distribution(16, 18))
    survivors = {}
    for pairs in pair_types:
        for triple in triples:
            for a3, a4 in candidates:
                if triple[3] > (3 if a4 else 2):
                    continue
                a = (180 - a3 - 3 * a4, 15 + 3 * a3 + 8 * a4, 60 - 3 * a3 - 6 * a4, a3, a4)
                fixed = (56, 7, 0, 0, 0)
                one = tuple(a[t] - fixed[t] - sum(row[t] for row in pairs) - triple[t] for t in range(5))
                if min(one) < 0:
                    continue
                if star_macwilliams(block_distribution(pairs, triple, one)):
                    survivors[(a3, a4)] = survivors.get((a3, a4), 0) + 1
    print("Survivors (A40, A44) and number of aggregate distributions:", sorted(survivors.items()))
    return survivors


def length58_pair_possible(counts, tau, duplicates, half_lines):
    """Appendix A. Only the presence of each positive weight type is required."""
    available = [t for t in range(1, 6) if counts[t] - int(t == tau) > 0]
    types = tuple(combinations_with_replacement(available, 2))
    for outside in range(duplicates + 1):
        budget, cubic = local_moments(
            58, 28, 4, tau, 2 * half_lines, 0, dimension=7,
            duplicates=duplicates, residual_duplicates=outside,
        )
        assert budget == 6 - tau - 2 * duplicates + 4 * outside
        assert cubic == 7 * tau**2 - 57 * tau + 33 + half_lines - duplicates + 4 * outside
        for pairs in positive_pairs(types, budget):
            if sum(u * v * (u + v) for u, v in pairs) == cubic:
                return True
    return False


def check_length58():
    """Appendix A. Count integer distributions before and after local pair tests."""
    results = []
    for duplicates in (0, 1):
        # The third shifted moment drops by 3 for each two lines.
        at_zero = column_moments(58, 7, 0, duplicates)
        at_two = column_moments(58, 7, 2, duplicates)
        first, second, third_base = (shifted_moment(at_zero, 28, 4, j) for j in (1, 2, 3))
        assert (first, second, third_base) == (39, 75 + 4 * duplicates, 432 + 3 * duplicates)
        assert shifted_moment(at_two, 28, 4, 3) == third_base - 3
        before = after = 0
        high_types = range(2, 6)
        limits = [range(second // (t*t) + 1) for t in high_types]
        for high in product(*limits):
            a1 = first - sum(t * count for t, count in zip(high_types, high))
            a0 = 127 - a1 - sum(high)
            counts = (a0, a1, *high)
            if min(counts) < 0 or sum(t*t * a for t, a in enumerate(counts)) != second:
                continue
            cube = sum(t**3 * a for t, a in enumerate(counts))
            half_lines, remainder = divmod(third_base - cube, 3)
            if half_lines < 0 or remainder:
                continue
            before += 1
            if all(length58_pair_possible(counts, t, duplicates, half_lines)
                   for t in high_types if counts[t]):
                after += 1
        results.append((duplicates, before, after))
    print("Length 58 (duplicate pairs, global counts, after pair tests):", results)
    assert results == [(0, 20, 0), (1, 22, 0)]


def aggregate_coset_bounds():
    """Section 6. Enumerate counts of weights and coefficients in (9), (10)."""
    side_types = ((1, 2), (3, 0), (0, 1), (1, 0))
    spectrum_counts = set()
    for triple in combinations_with_replacement(side_types, 3):
        sizes, outside = zip(*triple)
        for common in range(min(sizes) + 1):
            union = sum(sizes) - 2 * common
            for repeated in range(min(outside) + 1):
                active = 8 - sum(outside) + 2 * repeated
                if 3 <= union <= 7 and 0 <= active <= 8:
                    spectrum_counts.add((union, active))

    grouped = {}
    for odd, n3, n4 in product((2, 6, 8, 10, 14), range(3, 7), (0, 1)):
        n2 = (18 - odd) // 2 - n3 - 2 * n4
        if n3 > odd or not 0 <= n2 <= 16 - odd - n4:
            continue
        for union, active in spectrum_counts:
            if union - 2 * active == odd // 2 - 2 * n3 - 4 * n4:
                grouped.setdefault(7 - union, []).append((odd, n3, n4, active))
    expected = {
        0: [(6, 4, 0, 6), (6, 4, 1, 8), (6, 6, 0, 8)],
        2: [(6, 3, 0, 4), (6, 3, 1, 6), (6, 5, 0, 6), (10, 4, 0, 4)],
        3: [(8, 3, 1, 5), (8, 5, 0, 5)],
        4: [(6, 4, 0, 4), (6, 4, 1, 6), (6, 6, 0, 6), (10, 3, 0, 2)],
    }
    grouped = {n: sorted(rows) for n, rows in grouped.items()}
    assert grouped == expected
    # The bounds are proved by inversion on the three-dimensional quotient.
    capacity = {0: 1, 2: 2, 3: 4, 4: 3}
    surviving = set()
    for n, rows in sorted(grouped.items()):
        print(f"N={n}, aggregate (odd, n3, n4, F):", rows)
        for odd, n3, n4, active in rows:
            if n3 <= capacity[n] and not (n == 4 and odd == 10):
                surviving.add((n3, n4))
    print("Local counts after quotient bounds:", sorted(surviving))
    assert surviving == {(3, 1)}


if __name__ == "__main__":
    check_length58()
    check_moments()
    local = check_60()
    candidates = [
        (a3, a4) for a3, a4 in local
        if 80 - 2 * a3 - 8 * a4 <= 66 and 16 + 4 * a3 + 8 * a4 >= 64
    ]
    assert candidates == [(10, 1)] + [(i, 0) for i in range(12, 20)]
    print("After the cubic and line bounds:", candidates)
    aggregate_coset_bounds()
    remaining = check_three_lines(candidates)
    assert remaining == {(10, 1): 49, (12, 0): 4, (13, 0): 4, (14, 0): 3}
    print("All integer checks passed.")
