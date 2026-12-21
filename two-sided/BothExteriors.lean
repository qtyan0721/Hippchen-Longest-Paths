/-! One-sided numerical consequences for the exterior-path condition.
All graph inequalities are supplied as premises. Lean 4.33.1. -/
namespace HippchenSide

theorem oneSideStart (k t δ h B N : Nat) (hk : 13 ≤ k)
    (small : 13*h ≤ 2*k+12) (ht : k = t+δ) (hd : 1 ≤ δ)
    (hb : h = B+1+δ) (hn : N = t+1) :
    13*B+14 ≤ 2*N ∧ 2+4*(B+h/2) < N ∧ 4*B+8 < N ∧ 26*B+30 ≤ 5*N := by
  omega

theorem spacing (B h a m r : Nat)
    (ha : a ≤ B+m+r) (hm : m ≤ h/2) (hr : 2*r ≤ a) :
    a ≤ 2*(B+h/2) := by omega

theorem charge (B N J g f : Nat) (hn : 13*B+14 ≤ 2*N)
    (hj : J ≤ 2*B) (hg : g ≤ 2*B)
    (hf : N ≤ f+2+2*J) (hi : N ≤ 4+3*J+g) :
    let M := max J g
    13*B ≤ 8*M ∧ M ≤ 2*B ∧ 13*B+10 ≤ 2*f+4*M := by
  dsimp
  omega

theorem contradiction (h B M f : Nat) (hh : B+2 ≤ h) (hlo : 13*B ≤ 8*M)
    (hhi : M ≤ 2*B) (hf : 13*B+10 ≤ 2*f+4*M) :
    2*((h+1)*B) < f*(h+1+M-2*B) := by
  let x := M-B
  let y := h+1-B
  have hx : M = x+B := by unfold x; omega
  have hy : h+1 = y+B := by unfold y; omega
  have hc : h+1+M-2*B = y+x := by omega
  have hfb : 2*B < f := by omega
  have hy' : 0 < y := by omega
  have h1 : 5*(B*B)+8*(x*x) ≤ 13*(B*x) := by
    have ha : 5*B ≤ 8*x := by omega
    let w := B-x
    have hw : B = w+x := by unfold w; omega
    have z : 5*(B*w) ≤ 8*(x*w) := by
      rw [←Nat.mul_assoc,←Nat.mul_assoc]
      exact Nat.mul_le_mul_right w ha
    have hz : B*B = B*w+B*x := by rw [←Nat.mul_add, ←hw]
    have hz' : B*x = x*w+x*x := by rw [←Nat.mul_add, ←hw, Nat.mul_comm B x]
    omega
  have h2 : 13*(B*x)+10*x ≤ 2*(f*x)+(4*(x*x)+4*(B*x)) := by
    have hz := Nat.mul_le_mul_right x hf
    rw [hx,Nat.mul_add 4 x B] at hz
    simp only [Nat.add_mul, Nat.mul_assoc] at hz
    exact hz
  have h3 : 3*(B*B) ≤ 5*(B*x) := by
    rw [←Nat.mul_assoc, Nat.mul_comm 3 B, Nat.mul_assoc,
        ←Nat.mul_assoc 5, Nat.mul_comm 5 B, Nat.mul_assoc B 5]
    exact Nat.mul_le_mul_left B (by omega)
  have h4 : 2*(B*B) ≤ f*x := by omega
  have h5 := Nat.mul_lt_mul_of_pos_right hfb hy'
  rw [Nat.mul_assoc] at h5
  rw [hc,hy,Nat.add_mul,Nat.mul_add f, Nat.mul_comm y B]
  omega

end HippchenSide

#print axioms HippchenSide.oneSideStart
#print axioms HippchenSide.spacing
#print axioms HippchenSide.charge
#print axioms HippchenSide.contradiction
