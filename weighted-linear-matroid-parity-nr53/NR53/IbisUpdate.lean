import NR53.WrenCorrect

/-! Assemble only the group keys affected by edits, extra candidates, or written headers. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.Look.ScanEnv
open Finset Reserve Alarm OrderTree Reserve.Splice Reserve.Bundle Reserve.Head
open Skew Skew.Hubs Wedge Skew.Hubs.Delayed Scope
open Stages Phys Phys.Bands Activity Pilot
variable {F X : Type} [Field F] [DecidableEq F] {n : ℕ} {U H : Type} [Fintype U]
  {D : Family F (Fin n) U} {R : Hubs D H} {x : Cabinet F} {P : H → FamilyOut F (Fin n)}
  {w : Look R x P} {c : w.ScanEnv} {u v z : c.Place} {i : Fin n} {K C k t τ b e l j r m : ℕ}
variable {α κ α' : ℕ} {g : OrderTree.Log.Book}
open Reserve.Panel
variable {s : Pause F} {d₀ : Delayed.Desk F w.peel.Tops (Fin n)} {T : Finset ℕ}
  {q : Reserve.Index} {a : c.Place} {t₄ e₄ j₄ m₄ : ℕ}
variable (y : Look w.peel.hubs (hopBack x) w.peel.parts)
open Skew.Hubs.EndTime Wedge.Ladder Reserve.Recall Skew.Hubs.Guide Classical
open Reserve.Strand
variable {tips : Mem ℕ} {roots src : Ids} {i' : Fin n}
variable {S₁ : Mem ℕ} {p₉ : ℕ → ℕ × ℕ} {k₉ a₉ : ℕ}
variable {h : Opening c tips roots}
variable {a₀ : TagTable} {g₉ : Log.Book} {ν : Fin n → ℕ}
  {S₀ S₂ labels ps ps' entries : Mem ℕ}
variable {a₁ a₂ : Filing} {f₀ : Reserve.Shelf}
  {d₁ : Drawer F}

abbrev KeyRequest (F : Type) := ((Mem ℕ × Mem ℕ) × Ids × Ids) × Drawer F

def touched (z : KeyRequest F) :=
  union3 (stamps z.1.1.1 z.1.1.2 z.1.2.1).1
    (keyList z.1.1.2 (serial (extentOf z.2))) z.1.2.2

def patchWork (z : KeyRequest F) :=
  tabWork z.2.1 z.2.2.2.1 + (3*z.1.2.1.1+z.1.2.2.1)*queryRate z.2.1

theorem touched_length (z : KeyRequest F) :
    (touched z).1.1 ≤ 3*z.1.2.1.1 + extentOf z.2 + z.1.2.2.1 :=
  (union3_bound ..).trans (Nat.add_le_add_right
    (Nat.add_le_add_right (stamps_le ..) _) _)

theorem patch_cover (z : KeyRequest F) :
    (3*z.1.2.1.1 + extentOf z.2 + z.1.2.2.1)*queryRate z.2.1 ≤ patchWork z := by
  rw [show 3*z.1.2.1.1 + extentOf z.2 + z.1.2.2.1 =
    extentOf z.2 + (3*z.1.2.1.1 + z.1.2.2.1) by omega,Nat.add_mul]
  apply Nat.add_le_add_right
  exact (Nat.mul_le_mul_right _ (reach_bill ..)).trans
    ((Nat.le_add_left _ _).trans (Nat.le_succ _))

theorem patch_length (z : KeyRequest F) :
    3*z.1.2.1.1 + extentOf z.2 + z.1.2.2.1 ≤ patchWork z :=
  (Nat.le_mul_of_pos_right _ (query_one _)).trans (patch_cover z)

theorem patch_budget : Budget (fun z : KeyRequest F => (patchWork z:ℝ)) := by
  intro z
  exact Nat.one_le_cast.mpr (by unfold patchWork tabWork; omega)

/-! Pay for reading the extent and building all three sets from their input lists. -/
theorem paid_touched (F : Type) [Field F] [DecidableEq F] :
    Paid F (id (α:=KeyRequest F)) touched (fun i => (patchWork i:ℝ)) := by
  let T := fun i : KeyRequest F => (patchWork i:ℝ)
  have h : Budget T := patch_budget
  have z := Paid.input (F:=F) (a:=id (α:=KeyRequest F)) (T:=T)
  have b (i : KeyRequest F) : (i.1.2.1.1:ℝ) ≤ T i :=
    Nat.cast_le.mpr (by have := patch_length i; omega)
  have p (i : KeyRequest F) : (extentOf i.2:ℝ) ≤ T i :=
    Nat.cast_le.mpr (by have := patch_length i; omega)
  have a := z.snd.fst.snd.fst.fst.fst
  have d := paid_reach a.snd a.fst z.snd.snd.snd.fst h
    (fun i => Nat.cast_le.mpr (by change i.2.2.2.1.2.1.1 ≤ patchWork i; unfold patchWork tabWork;omega))
  have l := d.seq (paid_serial (n:=fun i : KeyRequest F => extentOf i.2) h p)
  have e := paid_stamps z.fst.fst.fst z.fst.fst.snd z.fst.snd.fst h b
  have q := paid_keyList z.fst.fst.snd l h p
  refine paid_union3 h e.fst q z.fst.snd.snd ?_ p ?_
  · intro i
    exact Nat.cast_le.mpr ((stamps_le ..).trans (by have := patch_length i;omega))
  intro i
  exact Nat.cast_le.mpr (by have := patch_length i;omega)

/-! Patch the selected axis and the parent's stable handle by two explicitly charged folds. -/
abbrev ParentPatch (F : Type) := KeyRequest F × Mem ℕ × TagTable × Mem ℕ × Mem ℕ

def patchPin (z : ParentPatch F) (k : ℕ) := choosePin z.1.2 z.2.1 k

def patchTag (z : ParentPatch F) (k : ℕ) :=
  z.2.2.1.2.1 (Reserve.Strand.retain z.1.2 z.2.1 (patchPin z k))

def patchParents (z : ParentPatch F) :=
  let d := (touched z.1).1
  (overWrite z.2.2.2.1 (patchPin z) d,overWrite z.2.2.2.2 (patchTag z) d)

def patchRate (z : ParentPatch F) : ℝ := queryRate z.1.2.1

theorem patch_unit : Budget (patchRate (F:=F)) :=
  fun _ => Nat.one_le_cast.mpr (query_one _)

theorem paid_patchPin (F : Type) [Field F] [DecidableEq F] :
    Paid F (fun z : ParentPatch F × ℕ => (z.1,z.2))
      (fun z => patchPin z.1 z.2) (fun z => patchRate z.1) :=
  paid_choosePin Paid.input.fst.fst.snd Paid.input.fst.snd.fst Paid.input.snd (fun _ => le_rfl)

theorem paid_patchTag (F : Type) [Field F] [DecidableEq F] :
    Paid F (fun z : ParentPatch F × ℕ => (z.1,z.2))
      (fun z => patchTag z.1 z.2) (fun z => patchRate z.1) := by
  have z := Paid.input (F:=F) (a:=fun z : ParentPatch F × ℕ => (z.1,z.2))
    (T:=fun z => patchRate z.1)
  have p := paid_retain z.fst.fst.snd z.fst.snd.fst (paid_patchPin F) (fun _ => le_rfl)
  exact (z.fst.snd.snd.fst.snd.fst.pair p).thenFixed (Fixed.left.get Fixed.right)
    (fun z => patch_unit z.1)

theorem patch_program (F : Type) [Field F] [DecidableEq F] :
    ∃ (p : Code F (ParentPatch F) (Mem ℕ × Mem ℕ)) (C : ℕ), ∀ z,
      (p.run z).1 = patchParents z ∧ (p.run z).2 ≤ C*patchWork z.1 := by
  let T := fun z : ParentPatch F => (patchWork z.1:ℝ)
  have h : Budget T := fun i => patch_budget i.1
  have z := Paid.input (F:=F) (a:=id (α:=ParentPatch F)) (T:=T)
  have p := z.fst.seq ((paid_touched F).pull (fun z : ParentPatch F => z.1))
  have b (i : ParentPatch F) : ((touched i.1).1.1:ℝ)*patchRate i ≤ T i := by
    unfold patchRate T
    rw [← Nat.cast_mul,Nat.cast_le]
    exact (Nat.mul_le_mul_right _ (touched_length _)).trans (patch_cover _)
  have f := paid_overWrite (u:=patchPin) z.snd.snd.snd.fst p.fst h patch_unit b (paid_patchPin F)
  have l := paid_overWrite (u:=patchTag) z.snd.snd.snd.snd p.fst h patch_unit b (paid_patchTag F)
  obtain ⟨prog,C,e⟩ := f.pair l
  refine ⟨prog,C,fun i => ⟨(e i).1,?_⟩⟩
  exact_mod_cast (show ((prog.run i).2:ℝ) ≤ C*(patchWork i.1:ℝ) from (e i).2)

end NR53.Front.Look.ScanEnv
