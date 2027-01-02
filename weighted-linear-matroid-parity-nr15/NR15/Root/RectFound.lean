import NR15.Root.RectWitness

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Partition
open NR53 NR15.Run Finset NR15.Root.Flag NR15.Root.Flag.M1
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module

variable {F I : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
    {K : Matrix I I F} {h : I → I} {e : I → ℕ} {χ : I → Bool} {p : I → ℤ}
    {S T U V B : Finset I} {v : Seed F} {f : I → F} {l t u : Stack} {L M : List (Section I F)}
    {i j k : I} {m n a b : ℕ} {A C : Inventory F} {q : Mem Bool} {D : Mem F}

variable {x : Trial F}
def valid (e : I → ℕ) (S : Finset I) (l : Stack) := Stack.Lists l (S.image e)
def pending (e : I → ℕ) (T : Finset I) (q : Mem Bool) := ∀ i, q (e i) = true ↔ i ∈ T
def tryRows (v : Seed F) (q : Mem Bool) (l t : Stack) : Trial F :=
  ((matrix v,q),l,t)
variable (s : Stored K h e χ v)
    (l₀ : Stack.Lists l (S.image e)) (t₀ : Stack.Lists t (B.image e)) (q₀ : pending e T q)
local notation "trial" => tryRows v q l t

include s l₀ t₀ q₀

theorem inside (a : n < num trial) (b : wins trial n = true) :
    ∃ i ∈ S, ∃ j ∈ B, j ∈ T ∧ K j i ≠ 0 ∧ col trial n = e i ∧ line trial n = e j := by
  change n < l.1*t.1 at a
  have p : 0 < t.1 := by by_contra! w; rw [show t.1 = 0 by omega,mul_zero] at a; omega
  obtain ⟨i,m,r⟩ := mem_image.mp (l₀.get ((Nat.div_lt_iff_lt_mul p).mpr a))
  obtain ⟨j,u,w⟩ := mem_image.mp (t₀.get (Nat.mod_lt n p))
  change e i = col trial n at r
  change e j = line trial n at w
  rw [wins,← r,← w] at b
  change (q (e j) && decide (matrix v (e i) (e j) ≠ 0)) = true at b
  rw [Bool.and_eq_true,decide_eq_true_eq,q₀,s.input] at b
  exact ⟨i,m,j,u,b.1,b.2,r.symm,w.symm⟩

theorem checked (a : i ∈ S) (b : j ∈ B) (d : j ∈ T) (y : K j i ≠ 0) :
    ∃ n < num trial, wins trial n = true ∧ e i = col trial n := by
  obtain ⟨r,p,u⟩ := l₀.exists (mem_image_of_mem _ a)
  obtain ⟨z,t',w⟩ := t₀.exists (mem_image_of_mem _ b)
  have o : 0 < t.1 := by omega
  let n := z + t.1*r
  have c : col trial n = e i := by
    change l.2 ((z+t.1*r)/t.1) = _
    rw [Nat.add_mul_div_left _ _ o,Nat.div_eq_of_lt t',zero_add,u]
  have f : line trial n = e j := by
    change t.2 ((z+t.1*r)%t.1) = _
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt t',w]
  refine ⟨n,?_,?_,c.symm⟩
  · change z + t.1*r < l.1*t.1
    nlinarith
  rw [wins,c,f]
  change (q (e j) && decide (matrix v (e i) (e j) ≠ 0)) = true
  rw [Bool.and_eq_true,decide_eq_true_eq,q₀,s.input]
  exact ⟨d,y⟩

theorem chosen_line (a : (detect trial).1.1 = true) :
    ∃ j ∈ T, (detect trial).1.2 = e j ∧ ∃ i ∈ S, K j i ≠ 0 := by
  obtain ⟨n,r,u,_,z⟩ := (running_win trial _).1.1 a
  obtain ⟨i,m,j,_,w,b,_,l⟩ := inside s l₀ t₀ q₀ r u
  exact ⟨j,w,z.trans l,i,m,b⟩

theorem pointed_line (a : ((detect trial).2 (e i)).1 = true) :
    ∃ j ∈ T, ((detect trial).2 (e i)).2 = e j ∧ K j i ≠ 0 := by
  obtain ⟨n,r,u,b,z⟩ := ((running_win trial _).2 _).1 a
  obtain ⟨k,m,j,_,w,u,c,d⟩ := inside s l₀ t₀ q₀ r u
  have p := s.inj (b.trans c)
  exact ⟨j,w,z.trans d,p.symm ▸ u⟩

theorem fires (a : i ∈ S) (b : j ∈ B) (d : j ∈ T) (y : K j i ≠ 0) :
    (detect trial).1.1 = true ∧ ((detect trial).2 (e i)).1 = true := by
  obtain ⟨n,r,u,v⟩ := checked s l₀ t₀ q₀ a b d y
  exact ⟨(running_win trial _).1.2 _ r u trivial,((running_win trial _).2 _).2 _ r u v⟩

end NR15.Root.Partition
