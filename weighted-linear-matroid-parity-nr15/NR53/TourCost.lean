import NR53.TourMany
import NR53.Argmax

/-! Linear construction and logarithmic point replacement, including computation of the loop bound and all index arithmetic. -/
set_option autoImplicit false
namespace NR53.Tournament
section
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {a : I → X} {n l : I → ℕ} {h v : I → Mem ℕ} {e : I → Writes}

theorem maxN {i j : X → ℕ} (u : Fixed F i) (v : Fixed F j) :
    Fixed F (fun t => max (i t) (j t)) :=
  ((u.lt v).by_test v u).congr fun _ => by split <;> omega

theorem fixed_best {j : X → ℕ} {v : X → Mem ℕ} (s : Fixed F v) (u : Fixed F j) :
    Fixed F (fun t => best (v t) (j t)) := by
  have k := (Fixed.num 2).times u
  exact maxN (s.get k) (s.get (k.inc (.num 1)))

theorem fixed_up : Fixed F (fun s : State => up s) := by
  have v := Fixed.var (F:=F) (X:=State)
  have k := v.fst.quot (.num 2)
  exact k.pair (v.snd.put k (.by_test (k.eq (.num 0)) (.num 0) (fixed_best v.snd k)))

theorem paid_edit {i c : I → ℕ} (b : Budget T) (u : Paid F a n T)
    (p : Paid F a h T) (d : Paid F a i T) (s : Paid F a c T)
    (l : ∀ j, (logFactor (2*n j):ℝ) ≤ T j) :
    Paid F a (fun j => edit (n j) (h j) (i j) (c j)) T := by
  have y := Fixed.var (F:=F) (X:=ℕ × Mem ℕ × ℕ × ℕ)
  have k := y.fst.inc y.snd.snd.fst
  have v := (u.pair (p.pair (d.pair s))).thenFixed
    (k.pair (y.snd.fst.put k y.snd.snd.snd)) b
  have g := (u.thenFixed (((Fixed.num 2).times Fixed.var).asInt) b).seq
    (paid_log F _ b l)
  exact ((g.pair v).seq (Fixed.left.payScan Fixed.right (Fixed.right.seq fixed_up) _ b l)).snd

end

/-! Retrieve an attaining address of a maximum, with explicit tie breaking. Empty trees have no winner. The descent uses only comparisons of scalar keys. -/
section
variable {m k i j l t : ℕ} {v h g : Mem ℕ}

def descendTo (m : ℕ) (h : Mem ℕ) (k : ℕ) :=
  if k < m then (if h (2*k) < h (2*k+1) then 2*k+1 else 2*k) else k

def route (m : ℕ) (h : Mem ℕ) := scan 1 (fun _ => descendTo m h)
def winner (m : ℕ) (h : Mem ℕ) := route m h (logFactor (2*m)) - m

theorem Good.below (u : Good m v h) (a : 0 < k) (b : k < 2*m) :
    descendTo m h k < 2*m ∧ min m (2*k) ≤ descendTo m h k ∧
      0 < descendTo m h k ∧ h (descendTo m h k) = h k := by
  by_cases d : k < m
  · unfold descendTo
    rw [ite_eq_left d]
    split <;> rw [u.branch a d,best] <;> omega
  simp only [descendTo,ite_eq_right d]
  exact ⟨b,by omega,a,trivial⟩

theorem Good.route_ok (u : Good m v h) (a : 0 < m) (i : ℕ) :
    route m h i < 2*m ∧ min m (2^i) ≤ route m h i ∧
      0 < route m h i ∧ h (route m h i) = h 1 := by
  induction i with
  | zero => exact ⟨by simp only [route,scan];omega,by simp [route,scan],Nat.one_pos,rfl⟩
  | succ i ih =>
    obtain ⟨e,l,d,r⟩ := u.below ih.2.2.1 ih.1
    refine ⟨e,le_trans ?_ l,d,r.trans ih.2.2.2⟩
    rw [pow_succ]
    have v := ih.2.1
    omega

theorem Good.winner_ok (u : Good m v h) (a : 0 < m) :
    winner m h < m ∧ v (winner m h) = h 1 := by
  obtain ⟨e,g,_,r⟩ := u.route_ok a (logFactor (2*m))
  have d : m ≤ 2^logFactor (2*m) := by
    have l := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (2*m+2)
    rw [pow_succ] at l
    unfold logFactor;omega
  have t : m ≤ route m h (logFactor (2*m)) := by omega
  have x : winner m h < m := by unfold winner;omega
  exact ⟨x,by rw [← u.leaf x,winner,Nat.add_sub_of_le t,r]⟩

end

/-! The winning address is recovered by a logarithmic walk, including the computation of the walk length. No combined score-and-address encoding is used. -/
section
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {a : I → X} {n l : I → ℕ} {h v : I → Mem ℕ} {e : I → Writes}

theorem fixed_descend {m k : X → ℕ} {h : X → Mem ℕ} (u : Fixed F m) (v : Fixed F h)
    (d : Fixed F k) :
    Fixed F (fun t => descendTo (m t) (h t) (k t)) := by
  have a := (Fixed.num 2).times d
  have b := a.inc (Fixed.num 1)
  exact (d.lt u).by_test (((v.get a).lt (v.get b)).by_test b a) d

theorem paid_winner (b : Budget T) (u : Paid F a n T) (p : Paid F a h T)
    (l : ∀ j, (logFactor (2*n j):ℝ) ≤ T j) :
    Paid F a (fun j => winner (n j) (h j)) T := by
  have g := (u.thenFixed (((Fixed.num 2).times Fixed.var).asInt) b).seq (paid_log F _ b l)
  have e := Fixed.var (F:=F) (X:=((ℕ × Mem ℕ × ℕ) × ℕ) × ℕ)
  have v := e.fst.fst
  have r := (u.pair (p.pair g)).seq (Fixed.right.snd.payScan (.num 1)
    (fixed_descend v.fst v.snd.fst e.snd) _ b l)
  exact (r.pair u).thenFixed (Fixed.left.dec Fixed.right) b

end

end NR53.Tournament
