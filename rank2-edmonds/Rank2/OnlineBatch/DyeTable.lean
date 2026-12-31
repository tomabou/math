import Rank2.OnlineBatch.DyePick
import Rank2.Large.Profiles

/-! A packed table of dependent color partitions. Cells are tagged by
their actual color count. Reading another row gives the default empty
partition, which also covers out-of-range requests. -/
set_option autoImplicit false
namespace Rank2.Online.Batch.Dye
open Large Paint Listing
variable {E : Type} {c n : ℕ} {W : Wire}

variable {b : ℕ}

abbrev Entry (E : Type) := Σ n, Bands n E
abbrev Ledger (b : ℕ) (E : Type) := Slots (Fin b) (Entry E)

def nilMasks (n : ℕ) (E : Type) : Bands n E :=
  (Reader.const ∅,∅)

def entry (u : Entry E) (n : ℕ) : Bands n E :=
  if h : u.1=n then h ▸ u.2 else nilMasks n E

theorem entry_self (t : Bands n E) : entry ⟨n,t⟩ n = t := by simp [entry]

theorem entry_blank (n : ℕ) : entry (E:=E) ⟨0,nilMasks 0 E⟩ n = nilMasks n E := by
  by_cases h : 0=n
  · subst n;exact entry_self _
  simp [entry,h]

def lookup (d : Ledger b E) (n : ℕ) : Bands n E :=
  if hn : n<b then entry (Slots.view id d ⟨n,hn⟩) n else nilMasks n E

def profile (d : Ledger b E) : Assemble.Profile E :=
  fun n => bands (lookup d n)

def blank (b : ℕ) (E : Type) := Slots.blank (Fin b) (⟨0,nilMasks 0 E⟩ : Entry E)

theorem profile_blank (b : ℕ) (E : Type) :
    profile (blank b E).val = fun _ => (fun _ => ∅,∅) := by
  funext i
  rw [profile,lookup,blank,Slots.view_blank]
  split
  · rw [id,entry_blank]
    rfl
  rfl

theorem profile_put (d : Ledger b E) (t : Bands n E) (h : n<b) :
    profile (Slots.assign d ⟨n,h⟩ ⟨n,t⟩).val = Function.update (profile d) n (bands t) := by
  funext j
  by_cases e : j=n
  · subst j
    rw [Function.update_self,profile,lookup,dite_eq_left h,Slots.view_assign,Function.update_self]
    exact congrArg bands (entry_self t)
  rw [Function.update_of_ne e,profile,profile,lookup,lookup,Slots.view_assign]
  by_cases hj : j<b
  · rw [dite_eq_left hj,dite_eq_left hj,Function.update_of_ne]
    exact fun h => e (congrArg Fin.val h)
  simp [hj]

@[noinline, nospecialize] def insert (d : Ledger b E) (t : Bands n E) (h : n<b)
    (hc : 0<c := by decide) :
    EF' (Flow.note (Code.number (A:=W) n) (Function.update (profile d) n (bands t)))
      (profile (b:=b)) c (limit b+1+1) := by
  let y := Slots.assign d ⟨n,h⟩ (⟨n,t⟩ : Entry E)
  have hy : y.work ≤ limit b*16384 := by
    have hw := Slots.assign_work d ⟨n,h⟩ (⟨n,t⟩ : Entry E)
      (show Fintype.card (Fin b) ≤ b by simp)
    unfold y
    unfold rate limit at *
    omega
  refine EF'.fetch (fun _ => y) rfl hy (Slots.assign_peak ..) ?_
  intro z hz
  have h' : profile z = Function.update (profile d) n (bands t) := by
    rw [hz]
    exact profile_put d t h
  rw [← h']
  exact EF'.note (view:=profile) (EC.number n hc) z

@[noinline, nospecialize] def find (d : Ledger b E) (n : ℕ) : Run (Bands n E) :=
  if h : n<b then
    let x := d.val.read ⟨n,h⟩
    .step (entry x.val n) (x.work+48)
  else .step (nilMasks n E) 16

theorem find_value (d : Ledger b E) (n : ℕ) : (find d n).val = lookup d n := by
  unfold find lookup
  split <;> rfl

theorem find_work (d : Ledger b E) (n : ℕ) : (find d n).work ≤ limit b*16384 := by
  unfold find
  split
  · rename_i h
    have h₁ := (d.val.read_cost ⟨n,h⟩).1
    have h₂ : d.val.tree.depth ≤ limit b := d.property.trans
      (limit_mono (show Fintype.card (Fin b) ≤ b by simp))
    simp only [Run.step,limit] at *
    omega
  simp only [Run.step,limit]
  omega

theorem find_peak (d : Ledger b E) (n : ℕ) : (find d n).peak = 0 := by
  unfold find
  split <;> rfl

end Rank2.Online.Batch.Dye
