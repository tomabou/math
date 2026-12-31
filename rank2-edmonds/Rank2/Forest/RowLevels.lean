import Rank2.Forest.BudgetExtra

/-! Select the vertices which supply two additional rows to the main
pivot space. The old and new size arrays are both built from component
labels. All level rises and all activations are decoded explicitly. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest
open Code Run
open scoped Classical


namespace Epoch.RowDirectory
open BudgetCode Bfs.Device

variable {m p : ℕ} {A : Wire} {K : Type} [Field K] [DecidableEq K]
    {s : Lane m p} {e : Departure s}

def phase (D : Swing e) (v : Fin m) : Select A (Bool × Bool) :=
  .branch (.flag (s.Y.forest.active v)) (.label (true,true))
    (.branch (.flag (D.Z.forest.active v)) (.label (false,true)) (.label (false,false)))

def membership (D : Swing e) (v : Fin m) := (s.Y.forest.active v,D.Z.forest.active v)

theorem phase_ok (g : Gauge K) (x : A K) (D : Swing e) (v : Fin m) :
    Selects g (phase D v) x (fun t => t = membership D v) 4 0 := by
  refine Selects.branch (w:=1) (h:=0) (v:=2) (b:=0) (e:=s.Y.forest.active v)
    ⟨rfl,le_rfl,le_rfl⟩ ?_
  cases h : s.Y.forest.active v
  · refine Selects.branch (w:=1) (h:=0) (v:=0) (b:=0) (e:=D.Z.forest.active v)
      ⟨rfl,le_rfl,le_rfl⟩ ?_
    cases ht : D.Z.forest.active v <;> exact Selects.label (by simp [membership,h,ht])
  · have ht : D.Z.forest.active v = true := D.H.draft.extendsOld v h
    exact Selects.label (by simp [membership,h,ht])

def active (D : Swing e) : Select A (Fin m → Bool × Bool) :=
  Flow.collect (phase D)

theorem active_ok (g : Gauge K) (x : A K) (D : Swing e) :
    Selects g (active D) x (fun t => t = membership D) (m*4) 0 := by
  have h := Selects.collect (U:=fun v t => t = membership D v) (v:=fun _ => 4) (phase_ok g x D)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at h
  exact h.change fun _ h => funext h

abbrev TableOf (A : Wire) (Y : Memory m p) := Both A (GroupWrite.Directory Y.nodes)

def climb (Y Z : Memory m p) (v : Fin m) : Code (TableOf (TableOf A Y) Z) Flag :=
  .cond (.le (atVertex Z v) (.seq .fst (atVertex Y v))) (.flag false) (.flag true)

theorem climb_ok (g : Gauge K) (x : A K) (Y Z : Memory m p) (v : Fin m) :
    Meets ((climb (A:=A) Y Z v).run (height g) ((x,GroupWrite.size Y),GroupWrite.size Z))
      (rise Y Z v) (10*levels m+5) 0 := by
  have h := atVertex_ok g x Y v
  have hp : Meets ((Code.fst (A:=TableOf A Y) (B:=GroupWrite.Directory Z.nodes)).run
      (height g) ((x,GroupWrite.size Y),GroupWrite.size Z)) (x,GroupWrite.size Y) 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have ha := atVertex_ok (A:=TableOf A Y) g (x,GroupWrite.size Y) Z v
  have he : rise Y Z v = (if decide (Z.level v ≤ Y.level v) then false else true) := by
    apply Bool.eq_iff_iff.mpr
    simp [rise]
  rw [he]
  refine (choose_ok (b:=1) (c:=1) (BudgetCode.le ha (seq_meets hp h))
    ⟨rfl,le_rfl,le_rfl⟩ ⟨rfl,le_rfl,le_rfl⟩).weaken ?_ le_rfl
  omega

def taller (Y Z : Memory m p) : Select A (Support m) :=
  .keep (GroupWrite.sizes Y)
    (.keep (GroupWrite.sizes Z)
      ((Flow.readFlags (climb Y Z)).bind fun flags => .send flags (.seq .fst .fst)))

theorem taller_ok (g : Gauge K) (x : A K) (Y Z : Memory m p) :
    Selects g (taller Y Z) x (fun t => t = rise Y Z) (38*m*levels m) 0 := by
  have h := read_flags (climb_ok g x Y Z)
  rw [Fintype.card_fin] at h
  refine (Arrives.keep (GroupWrite.sizes_ok g x Y)
    (Arrives.keep (GroupWrite.sizes_ok (A:=TableOf A Y) g (x,GroupWrite.size Y) Z)
      (Arrives.bind (v:=0) (b:=0) h ?_))).weaken ?_ le_rfl
  · rintro _ _ ⟨rfl,rfl⟩
    exact Arrives.send ⟨rfl,le_rfl,le_rfl⟩ ⟨rfl,rfl⟩
  have h₁ : m ≤ m*levels m := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  ring_nf at h₁ ⊢
  omega

end Epoch.RowDirectory
end Rank2.Forest
