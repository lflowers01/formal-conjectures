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
# Cycles of weight divisible by $k$

Give a simple graph integer weights on its vertices and its edges. The weight of a subgraph is
the sum of the weights of its vertices and edges. Every weighted graph with minimum degree at
least $2k - 1$ has a cycle of weight divisible by $k$, and the paper conjectures that minimum
degree $k + 1$ already suffices. Weighted graphs with minimum degree $k$ and no such cycle
exist.

*Reference:* [Cycles of weight divisible by $k$](https://arxiv.org/abs/2407.01198)

**Cycles of weight divisible by $k$**
by *Ajit A. Diwan*
-/

@[expose] public section

open SimpleGraph

namespace Arxiv.«2407.01198»

/-- The weight of a cycle $c$ in a graph with vertex weights `wv` and edge weights `we`: the sum
of the weights of the vertices and of the edges on $c$. -/
def cycleWeight {V : Type*} {G : SimpleGraph V} {v : V} (wv : V → ℤ) (we : Sym2 V → ℤ)
    (c : G.Walk v v) : ℤ :=
  (c.support.tail.map wv).sum + (c.edges.map we).sum

/-- **Conjecture.** For $k \ge 2$, every finite simple graph with minimum degree at least
$k + 1$ and any integer weights on its vertices and edges has a cycle whose weight is divisible
by $k$. -/
@[category research open, AMS 5]
theorem exists_cycle_weight_dvd (k : ℕ) (hk : 2 ≤ k) {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : k + 1 ≤ G.minDegree) (wv : V → ℤ) (we : Sym2 V → ℤ) :
    ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ (k : ℤ) ∣ cycleWeight wv we c := by
  sorry

/-- The case $k = 3$ at minimum degree at least $4$ for arbitrary integer vertex and edge
weights. -/
@[category research solved, AMS 5,
  formal_proof using lean4 at
    "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-13-000000&version=1"]
theorem exists_cycle_weight_dvd.variants.three {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : 4 ≤ G.minDegree) (wv : V → ℤ) (we : Sym2 V → ℤ) :
    ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ (3 : ℤ) ∣ cycleWeight wv we c := by
  sorry

/-- Pure edge weights in any finite elementary abelian $2$-group $A$ ($|A| \ge 2$,
$\forall a \in A, a + a = 0$) at minimum degree at least $|A| + 1$. -/
@[category research solved, AMS 5,
  formal_proof using lean4 at
    "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-13-000000&version=1"]
theorem exists_cycle_weight_dvd.variants.two_torsion_pure_edge {V : Type*} [Fintype V]
    {A : Type*} [AddCommGroup A] [Fintype A] (hA : 2 ≤ Fintype.card A)
    (h2 : ∀ a : A, a + a = 0) (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : Fintype.card A + 1 ≤ G.minDegree) (we : Sym2 V → A) :
    ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ (c.edges.map we).sum = 0 := by
  sorry

/-- The case $k = 4$ at minimum degree at least $5$ when every integer vertex weight is even. -/
@[category research solved, AMS 5,
  formal_proof using lean4 at
    "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-13-000000&version=1"]
theorem exists_cycle_weight_dvd.variants.four_even_vertex_weights {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : 5 ≤ G.minDegree)
    (wv : V → ℤ) (hwv : ∀ u, 2 ∣ wv u) (we : Sym2 V → ℤ) :
    ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ (4 : ℤ) ∣ cycleWeight wv we c := by
  sorry

end Arxiv.«2407.01198»
