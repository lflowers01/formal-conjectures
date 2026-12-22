/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import FormalConjecturesUtil

/-!
# Intersecting families of triangulations

A family of triangulations of a convex $n$-gon is intersecting if any two of its triangulations
share a chord. Gil Kalai and Karen Meagher asked whether every intersecting family of
triangulations of an $n$-gon has size at most the Catalan number $C_{n-3}$, attained by all
triangulations containing a fixed ear (a chord between two vertices at cyclic distance $2$).

Olarte, Santos, Spreer, and Stump proved the upper bound $|\mathcal{F}| \le C_{n-3}$ for $n \le 7$
and reported an uncertified computer check for $n \le 9$. Leader and Tan verified the bound for
families whose members pairwise share a chord from a fixed vertex and proved bounds for
ear-intersecting families, and Tanaka formalized the exact ear-intersecting bound.

*References:*
* G. Kalai (with K. Meagher), [mathoverflow/114646](https://mathoverflow.net/questions/114646),
  *Intersecting family of triangulations* (2012).
* J. Olarte, F. Santos, J. Spreer, and C. Stump, *The EKR property for flag pure simplicial
  complexes without boundary*, J. Combin. Theory Ser. A 172 (2020), 105205;
  [arXiv:1710.02518](https://arxiv.org/abs/1710.02518).
* I. Leader and T. S. Tan,
  [Some results on intersecting families of triangulations](https://arxiv.org/abs/2610.39116).
* Open statement PR (unmerged): `google-deepmind/formal-conjectures` Issue #9816 / PR #9817
  (`e8f2b2efc628568c1650183822a58f0c59f83124`).
-/

@[expose] public section

namespace Arxiv.«2610.39116»

/-- A chord of the $n$-gon with vertices $0, \dots, n - 1$ is a pair $(a, b)$ with
$a + 2 \le b < n$ that is not the pair $(0, n - 1)$ of adjacent vertices. -/
def IsChord (n : ℕ) (c : ℕ × ℕ) : Prop :=
  c.1 + 2 ≤ c.2 ∧ c.2 < n ∧ ¬ (c.1 = 0 ∧ c.2 = n - 1)

/-- Two chords $(a, b)$ and $(c, d)$ with $a < b$ and $c < d$ cross if their endpoints
interleave. -/
def Crosses (c d : ℕ × ℕ) : Prop :=
  (c.1 < d.1 ∧ d.1 < c.2 ∧ c.2 < d.2) ∨ (d.1 < c.1 ∧ c.1 < d.2 ∧ d.2 < c.2)

/-- A triangulation of the $n$-gon is a set of $n - 3$ pairwise non-crossing chords. -/
def IsTriangulation (n : ℕ) (T : Finset (ℕ × ℕ)) : Prop :=
  (∀ c ∈ T, IsChord n c) ∧ (∀ c ∈ T, ∀ d ∈ T, ¬ Crosses c d) ∧ T.card = n - 3

/-- An ear of the $n$-gon is a chord between two vertices at cyclic distance $2$. -/
def IsEar (n : ℕ) (c : ℕ × ℕ) : Prop :=
  IsChord n c ∧ (c.2 = c.1 + 2 ∨ (c.1 = 0 ∧ c.2 = n - 2) ∨ (c.1 = 1 ∧ c.2 = n - 1))

/-- The ear-star of $e$ is the family of all triangulations of the $n$-gon containing $e$. -/
def IsEarStar (n : ℕ) (e : ℕ × ℕ) (ℱ : Finset (Finset (ℕ × ℕ))) : Prop :=
  IsEar n e ∧ ∀ T, T ∈ ℱ ↔ (IsTriangulation n T ∧ e ∈ T)

/-- A family of triangulations of the $n$-gon is intersecting if every two members share at
least one chord. -/
def IsIntersectingFamily (n : ℕ) (ℱ : Finset (Finset (ℕ × ℕ))) : Prop :=
  (∀ T ∈ ℱ, IsTriangulation n T) ∧ ∀ T ∈ ℱ, ∀ S ∈ ℱ, (T ∩ S).Nonempty

/-- A non-empty intersecting family of $n$-gon triangulations is non-trivial (non-star) if no
single chord belongs to every member of the family. -/
def IsNonTrivialIntersecting (n : ℕ) (ℱ : Finset (Finset (ℕ × ℕ))) : Prop :=
  IsIntersectingFamily n ℱ ∧ ℱ.Nonempty ∧ ¬ ∃ c, ∀ T ∈ ℱ, c ∈ T

/-- A finite set of $n$-gon triangulations is pairwise chord-disjoint if distinct members share
no chord. -/
def IsDisjointTriangulationSet (n : ℕ) (I : Finset (Finset (ℕ × ℕ))) : Prop :=
  (∀ T ∈ I, IsTriangulation n T) ∧ ∀ T ∈ I, ∀ S ∈ I, T ≠ S → Disjoint T S

/-- Ambient finite set of all $(n - 3)$-element pairwise non-crossing chord subsets of
$\{0, \dots, n - 1\}^2$. -/
def ambientTriangulations (n : ℕ) : Finset (Finset (ℕ × ℕ)) :=
  (((Finset.range n ×ˢ Finset.range n).filter (fun c ↦
      decide (c.1 + 2 ≤ c.2 ∧ c.2 < n ∧ ¬ (c.1 = 0 ∧ c.2 = n - 1)))).powersetCard (n - 3)).filter
    (fun T ↦ decide (∀ c ∈ T, ∀ d ∈ T,
      ¬ ((c.1 < d.1 ∧ d.1 < c.2 ∧ c.2 < d.2) ∨ (d.1 < c.1 ∧ c.1 < d.2 ∧ d.2 < c.2))))

/-- A rational weight assignment $w$ on $n$-gon triangulations is a fractional clique if $w$ is
nonnegative on `ambientTriangulations n` and sums to at most $1$ on every pairwise chord-disjoint
set of triangulations. -/
def IsFractionalClique (n : ℕ) (w : Finset (ℕ × ℕ) → ℚ) : Prop :=
  (∀ T ∈ ambientTriangulations n, 0 ≤ w T) ∧
    ∀ I, IsDisjointTriangulationSet n I → (∑ T ∈ I, w T) ≤ 1

/-- A rational number $q$ is the fractional clique number of the $n$-gon triangulation
intersection graph if $q$ is attained by a fractional clique and upper-bounds the total weight
of every fractional clique. -/
def HasFractionalCliqueNumber (n : ℕ) (q : ℚ) : Prop :=
  (∃ w, IsFractionalClique n w ∧ (∑ T ∈ ambientTriangulations n, w T) = q) ∧
    ∀ w, IsFractionalClique n w → (∑ T ∈ ambientTriangulations n, w T) ≤ q

/-- A convex quadrilateral has two triangulations. -/
@[category test, AMS 5]
theorem ambientTriangulations_four_card : (ambientTriangulations 4).card = 2 := by
  decide

/--
Kalai's conjecture: an intersecting family of triangulations of an $n$-gon has at most $T_{n-1}$
members, where $T_{n-1} = C_{n-3}$ is the number of triangulations of an $(n - 1)$-gon, and
$C_k$ is the $k$-th Catalan number.
-/
@[category research open, AMS 5]
theorem kalai_triangulations (n : ℕ) (hn : 4 ≤ n) (𝒯 : Finset (Finset (ℕ × ℕ)))
    (h𝒯 : ∀ T ∈ 𝒯, IsTriangulation n T) (hint : ∀ T ∈ 𝒯, ∀ S ∈ 𝒯, (T ∩ S).Nonempty) :
    𝒯.card ≤ catalan (n - 3) := by
  sorry

/-- Specification equivalence with `IsTriangulation`, Catalan count $C_{n-2}$, and ear-star
attainment of $C_{n-3}$ for $4 \le n \le 10$. -/
@[category textbook, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-18-000035"]
theorem kalai_triangulations.variants.ambientTriangulations_spec_and_card
    (n : ℕ) (hn : 4 ≤ n) (h10 : n ≤ 10) :
    (∀ T, T ∈ ambientTriangulations n ↔ IsTriangulation n T) ∧
      (ambientTriangulations n).card = catalan (n - 2) ∧
      ∃ e, ∃ ℱ, IsEarStar n e ℱ ∧ IsIntersectingFamily n ℱ ∧
        ℱ.card = catalan (n - 3) := by
  sorry

/-- For $4 \le n \le 10$, every pairwise chord-intersecting family of triangulations of the
convex $n$-gon has cardinality at most $C_{n-3}$ (proved for $n \le 7$ by Olarte, Santos,
Spreer, and Stump, 2020, Corollary 1.9). -/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-18-000035"]
theorem kalai_triangulations.variants.le_ten (n : ℕ) (hn : 4 ≤ n) (h10 : n ≤ 10)
    (ℱ : Finset (Finset (ℕ × ℕ))) (hℱ : ∀ T ∈ ℱ, IsTriangulation n T)
    (hint : ∀ T ∈ ℱ, ∀ S ∈ ℱ, (T ∩ S).Nonempty) :
    ℱ.card ≤ catalan (n - 3) := by
  sorry

/-- For $4 \le n \le 10$, a pairwise chord-intersecting family of triangulations of the convex
$n$-gon has cardinality $C_{n-3}$ if and only if it is the full ear-star of an ear chord. -/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-18-000035"]
theorem kalai_triangulations.variants.eq_catalan_iff (n : ℕ) (hn : 4 ≤ n) (h10 : n ≤ 10)
    (ℱ : Finset (Finset (ℕ × ℕ))) (hℱ : ∀ T ∈ ℱ, IsTriangulation n T)
    (hint : ∀ T ∈ ℱ, ∀ S ∈ ℱ, (T ∩ S).Nonempty) :
    ℱ.card = catalan (n - 3) ↔ ∃ e, IsEarStar n e ℱ := by
  sorry

/-- Hilton–Milner bound and attainment for $7$-gon triangulations: every non-trivial
intersecting family has cardinality at most $11$, and cardinality $11$ is attained. -/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-18-000035"]
theorem kalai_triangulations.variants.hilton_milner_seven :
    (∀ ℱ, IsNonTrivialIntersecting 7 ℱ → ℱ.card ≤ 11) ∧
      ∃ ℱ, IsNonTrivialIntersecting 7 ℱ ∧ ℱ.card = 11 := by
  sorry

/-- Hilton–Milner bound and attainment for $8$-gon triangulations: every non-trivial
intersecting family has cardinality at most $32$, and cardinality $32$ is attained. -/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-18-000035"]
theorem kalai_triangulations.variants.hilton_milner_eight :
    (∀ ℱ, IsNonTrivialIntersecting 8 ℱ → ℱ.card ≤ 32) ∧
      ∃ ℱ, IsNonTrivialIntersecting 8 ℱ ∧ ℱ.card = 32 := by
  sorry

/-- Fractional clique numbers of the diagonal-intersection graphs of $n$-gon triangulations for
$5 \le n \le 8$: $5 / 2$, $6$, $63 / 4$, and $133 / 3$, each exceeding $C_{n-3}$. -/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-18-000035"]
theorem kalai_triangulations.variants.fractional_clique_five_to_eight :
    HasFractionalCliqueNumber 5 (5 / 2) ∧
      HasFractionalCliqueNumber 6 6 ∧
      HasFractionalCliqueNumber 7 (63 / 4) ∧
      HasFractionalCliqueNumber 8 (133 / 3) := by
  sorry

end Arxiv.«2610.39116»
