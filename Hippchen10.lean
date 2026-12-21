/- Lean 4.33.1, Init only. Auxiliary lemmas, independent of the C++ enumeration. -/
namespace Hippchen10

variable {V : Type} {A : V → V → Prop} {z : V}

/-- The list contains all vertices after the initial vertex, including the target
    if the path has at least one edge. Every step avoids its own suffix. -/
inductive SimpleTo (A : V → V → Prop) (z : V) : V → List V → Prop where
  | stop : SimpleTo A z z []
  | step {u v : V} {l : List V} : A u v → u ≠ v → u ∉ l →
      SimpleTo A z v l → SimpleTo A z u (v :: l)

theorem SimpleTo.nodup {x : V} {l : List V} (p : SimpleTo A z x l) :
    (x :: l).Nodup := by
  induction p with
  | stop => simp
  | step _ h k _ ih => exact List.nodup_cons.mpr ⟨by simp [h,k],ih⟩

/-- Reachability defined without distances or paths with distinct vertices. -/
inductive Reach (A : V → V → Prop) (z : V) : V → Prop where
  | done : Reach A z z
  | via {u v : V} : A u v → Reach A z v → Reach A z u

theorem Reach.simple {x : V} (p : Reach A z x) :
    ∃ l, SimpleTo A z x l := by
  have suffix : ∀ {v : V} {l}, SimpleTo A z v l →
      ∀ u, u ∈ v :: l → ∃ m, SimpleTo A z u m := by
    intro v l hs
    induction hs with
    | stop =>
      intro u hu
      simp at hu
      subst u
      exact ⟨_, .stop⟩
    | step e h k p ih =>
      intro u hu
      rcases List.mem_cons.mp hu with rfl|hu
      · exact ⟨_, .step e h k p⟩
      · exact ih _ hu
  induction p with
  | done => exact ⟨_, .stop⟩
  | @via u v a _ ih =>
    obtain ⟨m,h⟩ := ih
    by_cases hu : u ∈ v :: m
    · exact suffix h _ hu
    · simp only [List.mem_cons, not_or] at hu
      exact ⟨_, .step a hu.1 hu.2 h⟩

theorem suffixAvoid {u y x : V} {l : List V} (p : SimpleTo A z u l)
    (hy : y ∈ u :: l) (hx : x ∉ u :: l) : ∃ m, SimpleTo A z y m ∧ x ∉ m := by
  induction p with
  | stop =>
    simp at hy
    subst y
    exact ⟨[], .stop, by simp⟩
  | step a b c q ih =>
    simp only [List.mem_cons, not_or] at hx
    rcases List.mem_cons.mp hy with rfl|hy
    · exact ⟨_, .step a b c q, by simp [hx]⟩
    · exact ih hy (by simp [hx])

/-- Either orientation of a given edge may be needed. Any actual undirected
    edge must start a simple chain to each required vertex in the component. -/
theorem firstEdge {x y : V} (xy : A x y) (yx : A y x) (hne : x ≠ y)
    (p : Reach A z x) :
    (∃ l, SimpleTo A z x (y :: l)) ∨ (∃ l, SimpleTo A z y (x :: l)) := by
  obtain ⟨l,hl⟩ := p.simple
  by_cases h : y ∈ l
  · left
    cases hl with
    | stop => simp at h
    | step e d f q =>
      obtain ⟨m,hm,k⟩ := suffixAvoid q h (x := x) (by simp [d,f])
      exact ⟨_, .step xy hne k hm⟩
  · exact Or.inr ⟨_, .step yx (Ne.symm hne) h hl⟩

/-- A set of marked positions on 0,...,bound-1 without consecutive marks. -/
theorem separated (f : Nat → Nat) (hf : ∀ i, f i ≤ 1)
    (hn : ∀ i, f i + f (i+1) ≤ 1) (n : Nat) :
    (List.range n |>.map f).sum ≤ (n+1)/2 := by
  match n with
  | 0 => simp
  | 1 => simpa using hf 0
  | m+2 =>
    have h := separated f hf hn m
    rw [List.range_succ, List.range_succ, List.map_append, List.sum_append,
        List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    have a := hn m
    omega
termination_by n

theorem missingBound (k t h δ r a inside outside : Nat)
    (ht : k = t + δ) (hs : a ≤ t) (hdeg : k ≤ t - a + inside + outside + r)
    (hi : inside + 1 ≤ h) (ho : outside ≤ h/2) (hr : 2*r ≤ a) :
    a + 2*δ ≤ 2 * (h - 1 + h/2) := by omega

/-- The first exposure estimate suffices to produce an oriented interval.
    N = t + 1. The stronger budget is used again after fixing each endpoint. -/
theorem firstBudget (k t h δ C : Nat) (_hh : 2 ≤ h) (hk : 7 ≤ k)
    (ha : 8*h ≤ k+11) (ht : k = t + δ) (hd : 1 ≤ δ)
    (hc : C + 1 = h + h/2) (hle : δ ≤ C) :
    2 + 4 * (C-δ) < t+1 ∧ 4 + 8*(h-1-δ) < t+1 := by
  by_cases h' : h = 2
  · omega
  · omega

/-- In a path minimizing total missing incidences, changing either end
    individually to one with at most m missing incidences bounds both. -/
theorem replaceBoth (a b x y m : Nat)
    (ha : a + b ≤ x + b) (hb : a + b ≤ a + y)
    (hx : x ≤ m) (hy : y ≤ m) : a + b ≤ 2*m := by omega

/-- A first isolated interval is forced, using the weaker J bound. -/
theorem findIsolated (N B J F : Nat) (hn : 4 + 8*B < N)
    (hj : J ≤ 4*B) (hf : F ≤ 2+J) : 2*F < N := by omega

/-- Final count after using an isolated interval. -/
theorem exteriorCount (N B J F : Nat) (hn : 4 + 8*B < N)
    (hj : J ≤ 2*B) (hf : F ≤ 2+J) (hcount : N ≤ 2*F+J+2*B) :
    False := by omega

theorem exteriorOrder (n p k t h : Nat) (hun : 2*p ≤ n+t) (ht : t < k)
    (hpath : (h+2)*(k+1-h) ≤ p+1)
    (hn : n+k+2 ≤ 2*((h+2)*(k+1-h))) : False := by omega

/-- Ceiling in a partition of a run of length d into pieces of width w.
    loss = 0,1,2 means respectively that the first D, first w or zero
    vertices were excluded, in addition to the last w. Here D ≤ 2*w.
    Express the cut by a lower bound on d, avoiding variable division. -/
theorem pieceCharge (d D w loss q : Nat) (hw : 0 < w)
    (hd : D ≤ d) (hD : D ≤ 2*w) (hl : loss ≤ 2)
    (hcuts : q ≠ 0 → (q-1)*w + w + (if loss = 0 then D else
          if loss = 1 then w else 0) < d) :
    q*w + D ≤ loss*w + d := by
  by_cases hq : q = 0
  · subst q
    simp only [Nat.zero_mul, Nat.zero_add]
    omega
  have h := hcuts hq
  have he : (q-1)*w + w = q*w := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ q)]
  rw [he] at h
  by_cases h0 : loss = 0
  · simp [h0] at h ⊢
    omega
  by_cases h1 : loss = 1
  · simp [h1] at h ⊢
    omega
  have h2 : loss = 2 := by omega
  simp [h2] at h ⊢
  omega

/-- In the density count a doubly missing site is charged at most once
    after the two terms are added. Variables are already scaled by H₀. -/
theorem overlapCount (f0 m b e g sites pieces : Nat)
    (hs : sites + b ≤ m + g) (hp : pieces ≤ f0 + m + b + e) :
    sites + pieces ≤ f0 + 2*m + e + g := by omega

theorem densityBudget (k t h δ M F f : Nat) (hd : 1 ≤ δ) (ht : k = t+δ)
    (hb : 152*h ≤ k+123) (hm : M+3+δ = 4*h)
    (hF : F ≤ 2+2*M) (hf : f ≤ 7*F+4*M) :
    2*f + 2*M < t+1 := by omega

#print axioms SimpleTo.nodup
#print axioms firstEdge
#print axioms separated
#print axioms missingBound
#print axioms firstBudget
#print axioms replaceBoth
#print axioms findIsolated
#print axioms exteriorCount
#print axioms exteriorOrder
#print axioms pieceCharge
#print axioms overlapCount
#print axioms densityBudget
end Hippchen10
