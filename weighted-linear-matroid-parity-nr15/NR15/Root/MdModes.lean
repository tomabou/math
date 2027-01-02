import NR53.WideLabCartonOrder
import NR15.Root.MdPalette
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Ledger.Masks.Palette
open Finset Matrix Skew Postorder.Split Contacts.Remap.Runs
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n m k b t j o q i : ℕ} {p r : Mem Bool} {X Y : Type} {ι : Type*} {T U : ι → ℝ} {w : Ids}
  {f : Mem ℕ} {g : Mem Bool} {d : Table}
local notation "pt" => Postorder.Split.cut
variable {z : Sheet}
variable {a₀ : Raw}
open Agenda Pack
open Replace.Adaptive
variable {s : Script} {x y : Grid F}
variable {a : Raw} {F₀ : Mem (ℤ × ℤ)} {prices : Mem ℤ}
  {τ : Mem ℤ} {χ : Fin m → ℤ} {g₀ : Mem ℤ}
  {μ : Strip} {u : Mem ℕ} {δ : ℝ}

open Postorder.Split.Pages
variable {l : ℕ} {strip : Strip}


open Phys.Bands
variable {u₀ : Ids} {v : Postorder.Job F}

def striped (v : Postorder.Job F) (r : Mem Bool) (u₀ w : Ids) : Strip :=
  ((v.count,v.flags),fences v.count (edgeBits r v) u₀,w)

theorem strip_edge (h : k+1 < v.count) (t : (striped v r u₀ w).endBit k = false) :
    keyAt r v k = keyAt r v (k+1) := by
  by_contra d
  have e := (edge_test (Nat.lt_of_succ_lt h)).mpr (fun _ => d)
  change fences v.count _ _ k = false at t
  simp [fences,tab_in _ _ (Nat.lt_of_succ_lt h),e] at t

theorem striped_ranges (g : Phys.Bands.Compact v.width r v.1)
    (a : ∀ i, i < w.1 → w.2 i < v.width) :
    Layers (striped v r u₀ w) v.width r := by
  refine ⟨?_,fun _ h t => (g.same h (Nat.le_succ _) (strip_edge h t)).2,?_,?_,?_,?_,a⟩
  · intro i h
    change i+1 = v.count at h
    have b : i < v.count := by omega
    have y : edgeBits r v i = true := (edge_test b).mpr (by omega)
    change fences v.count _ _ i = true
    simp [fences,b,y]
  · intro k h t i y p
    exact (g.same h (Nat.le_succ _) (strip_edge h t)).1 (show (⟨i,y⟩ : Fin v.width) ∈ _ from p)
  · intro k h t i y b p
    let j : Fin v.width := ⟨i,y⟩
    exact agree_rows (congrArg Prod.fst (strip_edge h t)).symm j p
      (by simp [Phys.Bands.colors,j,b])
  · intro k h _
    obtain ⟨i,u,f⟩ := (g.live (Nat.lt_of_succ_lt h)).2
    exact ⟨i.val,i.isLt,by simpa [Phys.Bands.colors] using f,u⟩
  intro k l t h i p u w a r m
  rcases t.eq_or_lt with rfl|t
  · exact m
  exact g.nested h t (i:=⟨i,p⟩) u w (show (⟨a,r⟩ : Fin v.width) ∈ _ from m)

end NR53.Wedge.Spin.Deferred.Ledger.Masks.Palette
