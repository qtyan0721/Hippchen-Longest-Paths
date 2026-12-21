/-!
Arithmetic and cut lemmas for the two-terminal construction.
Lean 4.33.1, using Init only. Fan's path theorem and the graph construction
are hypotheses of the mathematical argument, not proved by this file.
-/
namespace HippchenAttachment

/-- At a vertex with a neighbours in one side and b in the other,
replace each nonempty class by one neighbour. -/
theorem mergeLoss (a b s : Nat) (ha : a < s) (hb : b < s) (hs : a + b ≤ s)
    (_hp : 2 ≤ s) :
    2*(a+b)+2 ≤ 2*s + (if a = 0 then 0 else 1) + (if b = 0 then 0 else 1) := by
  split <;> split <;> omega

/-- e counts internal edges, m counts incidences with the original contacts,
u counts incidences with their two replacements. -/
theorem cutBound (n d s e m u L : Nat) (_hn : 1 ≤ n)
    (hd : d*n < 2*e+2*m)
    (hh : 2*m+2*n ≤ 2*s*n+u)
    (hFan : 2*e+u ≤ L*n) : d+3 ≤ L+2*s := by
  apply Classical.byContradiction
  intro h
  have hle : L+2*s ≤ d+2 := by omega
  have hmul := Nat.mul_le_mul_right n hle
  rw [Nat.add_mul, Nat.add_mul d 2 n] at hmul
  omega

/-- A graph on a set with at least three vertices which crosses every cut
has two different neighbours at some vertex. This version takes a nonempty
side predicate and does not assume a finite vertex type. -/
theorem forkOfCuts {V : Type} (A : V → V → Prop)
    (hsym : ∀ u v, A u v → A v u)
    (hcut : ∀ S : V → Prop, (∃ u, S u) → (∃ v, ¬ S v) →
      ∃ x y, S x ∧ ¬ S y ∧ A x y)
    (a b c : V) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ x y z, y ≠ z ∧ A x y ∧ A x z := by
  obtain ⟨u,v,hu,hv,e⟩ := hcut (fun x => x = a) ⟨a,rfl⟩ ⟨b,Ne.symm hab⟩
  change u = a at hu
  subst u
  have out : ∃ t, ¬(t = a ∨ t = v) := by
    by_cases h : b = v
    · exact ⟨c,fun ht => ht.elim (Ne.symm hac) (fun hcv => hbc (h.trans hcv.symm))⟩
    · exact ⟨b,fun ht => ht.elim (Ne.symm hab) h⟩
  obtain ⟨x,y,hx,hy,ey⟩ := hcut (fun x => x = a ∨ x = v) ⟨a,Or.inl rfl⟩ out
  rcases hx with hx|hx
  · subst x
    exact ⟨a,v,y,fun he => hy (Or.inr he.symm),e,ey⟩
  · subst x
    exact ⟨v,a,y,fun he => hy (Or.inl he.symm),hsym _ _ e,ey⟩

/-- The coordinates of distinct long neighbours relative to a common site
give two distinct integers in [L,c-L]. -/
theorem circularFork (c L i j : Nat) (hne : i ≠ j)
    (hi : L ≤ i) (hj : L ≤ j) (hi' : i+L ≤ c) (hj' : j+L ≤ c) :
    2*L+1 ≤ c := by omega

theorem contactLower (d s c L : Nat)
    (hbound : d+3 ≤ L+2*s) (hfork : 2*L+1 ≤ c) :
    2*d+7 ≤ c+4*s := by omega

theorem example36 (s : Nat) (h : 2*25+7 ≤ 36+4*s) : 6 ≤ s := by omega

#print axioms mergeLoss
#print axioms cutBound
#print axioms forkOfCuts
#print axioms circularFork
#print axioms contactLower
#print axioms example36
end HippchenAttachment
/-!
Arithmetic of the end-block argument in the paper, using Init of Lean 4.33.1.
Lengths and vertex counts are natural numbers. The graph inequalities
in each statement are explicit premises.
-/
namespace EndBlock

/-- Here m+2 is the number of non-root vertices and x is the excess
of the number of contacts over the number of classes. -/
theorem classDensity (d g x L m : Nat)
    (hd : d*(m+2) < 2*(m+2) + L*(m+1) + 2*(g*(m+2)+x)) :
    d ≤ 1+2*g+x+L := by
  apply Classical.byContradiction
  intro h
  have hle : 2 + 2*g + x + L ≤ d := by omega
  have hm := Nat.mul_le_mul_right (m+2) hle
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.mul_assoc] at hd hm
  omega

/-- With at least two classes the excess term in the circumference
estimate is (g-2)(L-2). -/
theorem classCircle (d g x L c : Nat)
    (hg : 2 ≤ g) (hl : 2 ≤ L) (hd : d ≤ 1+2*g+x+L)
    (hc : 2*(g+x)+g*L ≤ c) : 2*d ≤ c+6 := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hg
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le hl
  simp only [Nat.add_mul, Nat.mul_add] at hc
  omega

/-- A single class of contacts cannot occur on a short cycle.
The variable m again counts non-root vertices minus two. -/
theorem oneClass (d s L m c : Nat)
    (hL : 2*(L+2) ≤ c) (hs : 2*s ≤ c)
    (hd : d*(m+2) < 2*(m+2)+L*(m+1)+2*s)
    (he : d*(m+2) < (m+2)*(m+3)+2*s) : 2*d ≤ c+6 := by
  apply Classical.byContradiction
  intro h
  have hle : L+6 ≤ d := by omega
  have hm := Nat.mul_le_mul_right (m+1) hle
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one] at hd hm he
  have ht : m+5 ≤ d := by omega
  have hh := Nat.mul_le_mul_right m ht
  rw [Nat.add_mul] at hh
  omega

theorem twoVertices (d a b i c : Nat)
    (hd : 2*d < 2+2*(a+b)) (ha : i ≤ a) (hb : i ≤ b)
    (hc : 2*(a+b) ≤ c+i) : 3*d ≤ 2*c := by omega

theorem twoLeaves (d a b c : Nat)
    (ha : d < 2+2*a) (hb : d < 2+2*b) (hc : 2*(a+b) ≤ c) :
    2*d ≤ c+2 := by omega

#print axioms classDensity
#print axioms classCircle
#print axioms oneClass
#print axioms twoVertices
#print axioms twoLeaves
end EndBlock

/-!
Additional constraints for Theorem 5, version 2.
All claims are arithmetic consequences of the stated graph inequalities.
-/
namespace ContactBounds

theorem oneGroup (d m s c L : Nat) (hc : c+3 ≤ 2*d)
    (hs : 2*s ≤ c) (hl : 2*(L+2) ≤ c) (hv : d < 2*(m+1))
    (hd : d*(m+1) < 2*(m+1)+L*m+2*s) : False := by
  have hle : L+4 ≤ d := by omega
  have hm := Nat.mul_le_mul_right m hle
  rw [Nat.add_mul] at hm
  simp only [Nat.mul_add, Nat.mul_one] at hd
  omega

/-- The lower bound on d in the case of at least two classes. -/
theorem minDensity (d q s c L : Nat)
    (hq : 2 ≤ q) (hl : 2 ≤ L)
    (hc : c+3 ≤ 2*d) (hg : 2*s+q*L ≤ c) : L+q+s ≤ d := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hq
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le hl
  simp only [Nat.add_mul, Nat.mul_add] at hg
  omega

/-- If s=q+x with at least one repeated singleton class, the
degree count contradicts minDensity. -/
theorem noRepeatedClass (d q x m L : Nat)
    (hl : 2 ≤ L) (hm : 2 ≤ m) (hb : L+q+(q+x) ≤ d)
    (hrem : d*m+L < (L+2*q)*m+2+2*x) : False := by
  have hh := Nat.mul_le_mul_right m hb
  have hx := Nat.mul_le_mul_left x hm
  simp only [Nat.add_mul, Nat.mul_assoc] at hh hrem
  rw [Nat.mul_comm x 2] at hx
  omega

/-- Total gap excess above q(L+2) leaves very little room on
the other side of the root. -/
theorem excess (q L e c d : Nat)
    (hq : 2 ≤ q) (hl : 2 ≤ L) (hc : c+3 ≤ 2*d)
    (hd : d = L+2*q+e) : c ≤ q*(L+2)+1+2*e := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hq
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le hl
  simp only [Nat.add_mul, Nat.mul_add]
  omega

theorem otherSide (q L e p d : Nat) (hl : 2 ≤ L) (he : e ≤ 1)
    (hp : 2 ≤ p) (hgap : 2*p ≤ 3+2*e) (hd : d = L+2*q+e) :
    p = 2 ∧ e = 1 ∧ q+1 ≤ d/2 := by omega

/-- The final pair of poles enforces the matching bound.
Here g is a lower bound on each gap length. -/
theorem poleCircle (q L e c d g : Nat)
    (hq : 2 ≤ q) (hl : 2 ≤ L) (hd : d = L+2*q+e)
    (hg : d+3 ≤ g+2*q) (hc : q*g ≤ c) : 2*d ≤ c+2 := by
  have hle : L+e+3 ≤ g := by omega
  have hmul := Nat.mul_le_mul_left q hle
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hq
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le hl
  simp only [Nat.add_mul, Nat.mul_add] at hc hmul
  omega

/-- A singleton followed by a double membership gives the extra
unit when the number of contact incidences is odd. -/
theorem edgeCircle (d b u c : Nat) (hd : d ≤ b) (hu : b ≤ 2*u)
    (hc : b+u ≤ c) (hextra : 2*u = b+1 → b+u+1 ≤ c) :
    3*((d+1)/2) ≤ c := by
  by_cases he : 2*u = b+1
  · have h := hextra he
    omega
  · omega

theorem thresholds25 :
    2*25 = 48+2 ∧ 3*((25+1)/2) = 39 ∧
    (∀ r : Nat, 25 < 2*r → 13 ≤ r) := by
  refine ⟨rfl,rfl,?_⟩
  intro r h
  omega

#print axioms oneGroup
#print axioms minDensity
#print axioms noRepeatedClass
#print axioms excess
#print axioms otherSide
#print axioms poleCircle
#print axioms edgeCircle
#print axioms thresholds25
end ContactBounds

