/-!
An indexed version of the contact lemma. Vertex indices run from 0 to n,
where n counts edges. The chosen neighbors occur at indices F 1,...,F m.
Only irreflexive undirected graphs are intended, but symmetry is enough.
-/
namespace HippchenIndex

variable {V : Type} (E : V → V → Prop)

def Path (p : Nat → V) (n : Nat) : Prop :=
  (∀ i, i < n → E (p i) (p (i+1))) ∧
  (∀ i j, i ≤ n → j ≤ n → p i = p j → i = j)

theorem contact (symm : ∀ a b, E a b → E b a)
    (p : Nat → V) (n m j : Nat) (hp : Path E p n) (hj : j ≤ n)
    (F : Nat → Nat)
    (ordered : ∀ i k, 1 ≤ i → i ≤ k → k ≤ m → F i + (k-i) ≤ F k)
    (adj : ∀ i, 1 ≤ i → i ≤ m → 1 ≤ F i ∧ F i ≤ n ∧ E (p 0) (p (F i))) :
    ∃ (q : Nat → V) (L : Nat), Path E q L ∧ m ≤ L ∧ q 0 = p j ∧
      (q L = p 0 ∨ q L = p n) ∧ ∀ t, t ≤ L → ∃ i, i ≤ n ∧ q t = p i := by
  by_cases h : m ≤ j
  · refine ⟨fun t => p (j-t), j, ⟨?_,?_⟩, h, rfl, Or.inl ?_, ?_⟩
    · intro t ht
      apply symm
      have he := hp.1 (j-(t+1)) (by omega)
      rw [show j-(t+1)+1 = j-t by omega] at he
      exact he
    · intro u v hu hv he
      have he' := hp.2 (j-u) (j-v) (by omega) (by omega) he
      omega
    · exact congrArg p (Nat.sub_self j)
    · intro t _
      exact ⟨j-t, by omega, rfl⟩
  · let i := F (j+1)
    obtain ⟨_, hi, ha⟩ := adj (j+1) (by omega) (by omega)
    have hg := ordered 1 (j+1) (by omega) (by omega) (by omega)
    have hu := ordered (j+1) m (by omega) (by omega) (by omega)
    have hl := (adj 1 (by omega) (by omega)).1
    have hm := (adj m (by omega) (by omega)).2.1
    have big : j < i := by unfold i; omega
    let L := j+1+(n-i)
    let r := fun t : Nat => if t ≤ j then j-t else i+(t-(j+1))
    have bound : ∀ t, t ≤ L → r t ≤ n := by
      intro t ht
      unfold r
      change i ≤ n at hi
      unfold L at ht
      split <;> omega
    refine ⟨fun t => p (r t), L, ⟨?_,?_⟩, ?_, ?_, Or.inr ?_, ?_⟩
    · intro t ht
      change E (p (r t)) (p (r (t+1)))
      by_cases htj : t < j
      · have hv := hp.1 (j-(t+1)) (by omega)
        rw [show j-(t+1)+1 = j-t by omega] at hv
        rw [show r t = j-t from if_pos (by omega),
            show r (t+1) = j-(t+1) from if_pos (by omega)]
        exact symm _ _ hv
      · by_cases he : t = j
        · subst t
          simp only [r, Nat.le_refl, if_true, Nat.sub_self,
            Nat.not_succ_le_self, if_false, Nat.add_zero]
          exact ha
        · have hr : r (t+1) = r t + 1 := by
            unfold r
            rw [if_neg (by omega), if_neg (by omega)]
            omega
          have hb := bound (t+1) (by omega)
          rw [hr] at hb ⊢
          exact hp.1 _ (by omega)
    · intro u v hu' hv' he
      have he' := hp.2 _ _ (bound u hu') (bound v hv') he
      unfold r at he'
      split at he' <;> split at he' <;> omega
    · unfold L i
      omega
    · exact congrArg p (show r 0 = j by simp [r])
    · apply congrArg p
      change i ≤ n at hi
      change r L = n
      unfold r L
      rw [if_neg (by omega)]
      omega
    · intro t ht
      exact ⟨r t, bound t ht, rfl⟩

end HippchenIndex
#print axioms HippchenIndex.contact
