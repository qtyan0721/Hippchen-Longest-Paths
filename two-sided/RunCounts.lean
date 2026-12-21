/-!
Integer implications used in the two-sided argument for Hippchen's conjecture.
Lean 4.33.1. The propositions about graphs are inputs to these implications.
-/
namespace HippchenCounts

theorem startingBounds (k t δ h B N : Nat) (hk : 13 ≤ k)
    (small : 26*h ≤ 5*k+22) (ht : k = t+δ) (hd : 1 ≤ δ)
    (hb : h = B+1+δ) (hn : N = t+1) :
    26*B+30 ≤ 5*N ∧ 2+2*(B+h/2+B/2) < N ∧ 4*B+8 < N := by
  omega

theorem emptyAndMarked (h B e a m r : Nat)
    (he : e ≤ B) (hr : 2*r ≤ e) (hm : m ≤ h/2) (ha : a ≤ B + m + r) :
    a ≤ B+h/2+B/2 := by omega

/-- Every selected run has two exposed tips. Counting one witness per
component first gives a run with at most one companion, then one with none. -/
theorem bootstrap (B N J s f : Nat) (hn : 26*B+30 ≤ 5*N)
    (hn' : 4*B+8 < N) (h0 : J ≤ 3*B) (hs : s+f = N) (hf : f ≤ 2+J)
    (pair : 2*s > f → J ≤ 2*B+2) :
    f < s := by
  have h := pair (by omega)
  omega

theorem isolated (N J b f g : Nat)
    (hs : f ≤ 2+J) (hg : g ≤ 2*b)
    (count : N ≤ 2*f + J + g) : N ≤ 4+3*J+2*b := by omega

theorem forwardHit (h D B b δ J r : Nat) (hb : h = B+1+δ)
    (hd : D = b+1+δ) (hj : J ≤ 2*b) (hr : 1 ≤ r) (hit : D+r ≤ h) :
    r+J+1 ≤ 2*B := by omega

theorem eitherTip (h B δ M r m : Nat) (hb : h = B+1+δ)
    (hm : M+2*δ ≤ 2*m) (hit : 2*(m+1)+r+1 ≤ 2*h) :
    r+M+1 ≤ 2*B := by omega

theorem shortWitness (h D B b δ N J r : Nat) (hb : h = B+1+δ)
    (hd : D = b+1+δ) (hδ : 1 ≤ δ) (hn : 26*B+30 ≤ 5*N)
    (hl : 4*h ≤ 5*D) (hi : N ≤ 4+3*J+2*b)
    (hr : r+J+1 ≤ 2*B) : r < D := by omega

theorem crossCount (B b N J K g g' f f' : Nat)
    (hn : 26*B+30 ≤ 5*N) (hb : b ≤ B)
    (hj : J ≤ 2*b) (hk : K ≤ 2*b) (hu : g ≤ 2*b) (hv : g' ≤ 2*b)
    (ha : N ≤ f+2+2*J) (ha' : N ≤ f'+2+2*K)
    (disjoint : f+f' ≤ g+g') :
    let M := max J g'
    22*B ≤ 15*M ∧ M ≤ 2*B ∧ 26*B+20 ≤ 5*f+10*M := by
  dsimp
  omega

theorem endgame (h B M f : Nat) (hh : B+2 ≤ h)
    (lo : 22*B ≤ 15*M) (hi : M ≤ 2*B)
    (hf : 26*B+20 ≤ 5*f+10*M) :
    (h+1)*B < f*(h+1+M-2*B) := by
  let x := M-B
  let y := h+1-B
  have hx : M = x+B := by unfold x; omega
  have hy : h+1 = y+B := by unfold y; omega
  have hc : h+1+M-2*B = y+x := by omega
  have hfb : B < f := by omega
  have hy' : 0 < y := by omega
  have h1 : 14*(B*B)+30*(x*x) ≤ 44*(B*x) := by
    have ha : 7*B ≤ 15*x := by omega
    let w := B-x
    have hw : B = w+x := by unfold w; omega
    have z : 7*(B*w) ≤ 15*(x*w) := by
      rw [←Nat.mul_assoc,←Nat.mul_assoc]
      exact Nat.mul_le_mul_right w ha
    have hz : B*B = B*w+B*x := by rw [←Nat.mul_add, ←hw]
    have hz' : B*x = x*w+x*x := by rw [←Nat.mul_add, ←hw, Nat.mul_comm B x]
    omega
  have h2 : 26*(B*x)+20*x ≤ 5*(f*x)+(10*(x*x)+10*(B*x)) := by
    have hz := Nat.mul_le_mul_right x hf
    rw [hx] at hz
    rw [Nat.mul_add 10 x B] at hz
    simp only [Nat.add_mul, Nat.mul_assoc] at hz
    exact hz
  have h3 : B*B ≤ 3*(B*x) := by
    rw [←Nat.mul_assoc, Nat.mul_comm 3 B, Nat.mul_assoc]
    exact Nat.mul_le_mul_left B (by omega)
  have h4 : B*B ≤ f*x := by omega
  rw [hc,hy,Nat.add_mul,Nat.mul_add]
  have := Nat.mul_lt_mul_of_pos_right hfb hy'
  rw [Nat.mul_comm y B]
  omega

end HippchenCounts
#print axioms HippchenCounts.startingBounds
#print axioms HippchenCounts.emptyAndMarked
#print axioms HippchenCounts.bootstrap
#print axioms HippchenCounts.isolated
#print axioms HippchenCounts.forwardHit
#print axioms HippchenCounts.eitherTip
#print axioms HippchenCounts.shortWitness
#print axioms HippchenCounts.crossCount
#print axioms HippchenCounts.endgame
