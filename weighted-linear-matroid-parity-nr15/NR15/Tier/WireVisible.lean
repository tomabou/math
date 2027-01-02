import NR15.Tier.WirePrint

/-! Locate the visible copy of each port by a short scan. Slot
zero denotes an unchanged ordinary axis. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Wire.Reader
open NR53 NR53.Phys NR53.Skew Classical Matrix Finset NR53.Front
open NR53.Phys.Bands NR53.Phys.Bands.Level
variable {F : Type} [Field F] [DecidableEq F]

def candidate (f : File F) (i m : ℕ) :=
  if m = 0 then decide (Print.showing f (Roll.ordinary i) 0)
  else decide (Print.pivot f (m-1) = i) && decide (Print.showing f (name f false (m-1)) 0)
def pick (f : File F) (i : ℕ) := largest (candidate f i) (fun _ => 0) f.1
def pointers (f : File F) := tab 0 (width f.2.1) (pick f)

def exposed (a : Mem ℕ) (Q : Grid F) (i j : ℕ) : F :=
  if a j = 0 then (if i = j then 1 else 0) else Q (a j-1) i

variable {E V : Type} [Fintype V] [Fintype E] [DecidableEq V]
  {n : ℕ} {x : Cabinet F} {T : Board F (Fin n) E V} {D : Trail V} {g : E → Key n}
  {root : Fin n → Fin n} {M : Matrix (Fin n) (Fin n) F → Matrix (Fin n) (Fin n) F}
  {d : Fin (directory x).1 ≃ E}
variable (c : Print.Effective x T D g root M) (u : Print.Full x g d)
include c

theorem plain (i : Fin n) :
    candidate (Print.file x) i.val 0 = true ↔ T.names.first i = T.port i := by
  have h := (c.out (Out.real i)).active 0
  rw [Print.nameLeg] at h
  rw [candidate,ite_eq_left rfl,decide_eq_true_eq,h,c.port (Out.real i)]

include u
theorem wire (i : Fin n) (k : Fin (directory x).1) :
    candidate (Print.file x) i.val (k.val + 1) = true ↔ T.names.extra (d k) false = T.port i := by
  have v : name (Print.file x) false k.val = Print.localAt x T g (T.names.extra (d k) false) := by
    have y := code c u k.castSucc false
    rw [Print.order_cast] at y
    exact y
  rw [candidate,ite_eq_right (Nat.succ_ne_zero _),Nat.add_sub_cancel,Bool.and_eq_true,
    decide_eq_true_eq,decide_eq_true_eq,v,(c.out (Out.tip _)).active,show Print.pivot (Print.file x) k.val = (g (d k)).2.val from (u k).name c.sound,Fin.val_inj]
  constructor
  · rintro ⟨e,t⟩
    rw [← e]
    exact (c.port (Out.tip _)).mpr t
  intro r
  have b := c.reg.anchor (d k)
  rw [r,c.valid.center] at b
  exact ⟨b.symm,(c.port (Out.tip _)).mp (r.trans (congrArg T.port b))⟩

theorem selected (i : Fin n) :
    candidate (Print.file x) i.val (pick (Print.file x) i.val) = true := by
  have m : ∃ j < (Print.file x).1, candidate (Print.file x) i.val j = true := by
    obtain ⟨j|⟨e,b⟩,w⟩ := T.names.surjective (T.port i)
    · change T.names.first j = T.port i at w
      have q := c.valid.original j
      rw [w,c.valid.center] at q
      subst j
      exact ⟨0,Nat.succ_pos _,(plain c i).mpr w⟩
    cases b
    · obtain ⟨k,rfl⟩ := d.surjective e
      exact ⟨k.val+1,Nat.succ_lt_succ k.isLt,(wire c u i k).mpr w⟩
    exact (inset c.trace e i w).elim
  obtain ⟨j,r,t⟩ := m
  exact (largest_spec _ (fun _ => 0) _ j r t).1

theorem at_port (Q : Grid F) (i j : Fin n) :
    exposed (pointers (Print.file x)) Q i.val j.val =
      view (port T) (canon (Print.book x T) (Print.order d)
        (block ((directory x).1+1) n Q)) i j := by
  have a := selected c u j
  have b : pick (Print.file x) j.val < (directory x).1+1 :=
    (largest_bound _ _ _).elim id (fun m => m.trans_lt (Nat.succ_pos _))
  rw [exposed,pointers,tab_in _ _ (show j.val < width (Print.file x).2.1 from j.isLt.trans_eq c.sound.dim.symm)]
  unfold view port
  simp only [Function.comp_apply]
  cases e : pick (Print.file x) j.val with
  | zero =>
    rw [e] at a
    rw [← (plain c j).mp a,ite_eq_left rfl]
    have m : oldAt (T.names.first j) = (Print.book x T).names.first j := rfl
    rw [m,canon_first]
    simp [axis,Pi.single_apply,eq_comm,Fin.val_inj]
  | succ k =>
    rw [e] at a b
    let m : Fin (directory x).1 := ⟨k,Nat.lt_of_succ_lt_succ b⟩
    rw [← (wire c u j m).mp a,ite_eq_right (Nat.succ_ne_zero _),Nat.add_sub_cancel]
    have l : oldAt (T.names.extra (d m) false) = outer (Print.book x T) (Print.order d) m.castSucc := by
      rw [outer,Print.order_cast]
      rfl
    rw [l,canon_outer]
    rfl

theorem dirty (i : Fin n) (e : pointers (Print.file x) i.val ≠ 0) :
    ∃ k : Fin (directory x).1, (g (d k)).2 = i ∧ pointers (Print.file x) i.val = k.val + 1 := by
  have a := selected c u i
  have b : pick (Print.file x) i.val < (directory x).1+1 :=
    (largest_bound _ _ _).elim id (fun m => m.trans_lt (Nat.succ_pos _))
  rw [pointers,tab_in _ _ (show i.val < width (Print.file x).2.1 from i.isLt.trans_eq c.sound.dim.symm)] at e ⊢
  cases l : pick (Print.file x) i.val with
  | zero => exact (e l).elim
  | succ k =>
    rw [l] at a b
    let m : Fin (directory x).1 := ⟨k,Nat.lt_of_succ_lt_succ b⟩
    have t := c.reg.anchor (d m)
    rw [(wire c u i m).mp a,c.valid.center] at t
    exact ⟨m,t.symm,rfl⟩

end NR15.Tier.Wire.Reader
