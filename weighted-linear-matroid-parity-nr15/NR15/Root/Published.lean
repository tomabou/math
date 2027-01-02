import NR15.Root.Publish

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Loom
open NR53 NR15.Run Finset NR15.Root.Flag Flag.Symbol Flag.Symbol.Sheet
open NR15.Root.Index (Job)
open NR15.Root.Flag.Wires (evaluate write)

variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {X D R V S T : Finset ℕ} {i j k l a b c m n p q r h : ℕ} {d u z : Bool}
    {x y w : Sheet F} {J : Net.Plan} {L M H : Log F} {t : Tag F}
    {v : ℕ → I → F} {g : I → F} {χ : I → Bool} {price : I → ℤ} {η : ℕ → Finset I}
    {C C' : Wires.Code F} {o : Wires.Gate F} {mem : Mem F}

variable {P P' : Cable} {s s' : Program F}

variable {line : ℕ → Bool × ℤ} {shade : I → Bool × ℤ} {tags : Mem (Tag F)}

variable {keep : Mem Bool} {e : Hint F} {logs : Mem (Index.Message F)}

def tonesAt (χ : I → Bool) (p : I → ℤ) (j : I) := (χ j,p j)

variable {B : Pack F} {e₀ : I → ℕ}
    (c₀ : Fabric X D x y v L B line (tonesAt χ price))
include c₀
theorem Fabric.published (e : Inputs (input B) (x.named ∪ D) v e₀ χ)
    (η : ℕ → Finset I) :
    Wires.Correct e₀ χ price (base B) (Sheet.sequence x y v η L) (publish B) := by
  have s : Wires.len (publish B) = (Sheet.sequence x y v η L).length := by
    simpa [Sheet.sequence,publish,Wires.len] using c₀.size
  have h (j : ℕ) (l : j < L.length) : j < Loom.size B := c₀.size ▸ l
  refine ⟨s,?_,?_,Loom.published _,?_,?_,c₀.guard false all,c₀.guard true all,publish_le B⟩
  · intro i t j m
    simp only [Sheet.sequence,List.getElem_map] at m
    have a : i < L.length := by simpa [Sheet.sequence] using t
    have u := c₀.colors a j m
    rw [← listed_publish B (h i a)] at u
    exact congrArg Prod.fst u
  · intro i t j m
    simp only [Sheet.sequence,List.getElem_map] at m
    have a : i < L.length := by simpa [Sheet.sequence] using t
    have u := c₀.colors a j m
    rw [← listed_publish B (h i a)] at u
    exact congrArg Prod.snd u
  · intro m g d i t _
    have a : i < L.length := by simpa [Sheet.sequence] using t
    have u := c₀.hold (e false g m (fun j _ => d j trivial)) a (lit_true _) (keep:=all) rfl
    rw [← listed_publish B (h i a)] at u
    simpa only [Sheet.sequence,List.getElem_map] using! u
  intro m g d i t r
  have a : i < L.length := by simpa [Sheet.sequence] using t
  have l : Lit true (cell B i).2.1 := by
    rw [← listed_publish B (h i a)]; exact fun _ => r
  have z := c₀.hold (e true g m (fun j q => d j (q rfl))) a l (keep:=all) rfl
  rw [← listed_publish B (h i a)] at z
  simpa only [Sheet.sequence,List.getElem_map] using! z

theorem Fabric.full_size : (Wires.complete (publish B)).1.1 ≤ (y.free-x.free)+L.length := by
  have s := c₀.paid false all
  rw [choose_all (fun _ _ => rfl)] at s
  exact s

theorem Fabric.black_size : (Wires.restricted (publish B)).1.1 ≤ Index.fees y + y.lights L := by
  have s := c₀.paid true all
  rw [choose_all (fun _ _ => rfl)] at s
  exact s

end NR15.Root.Loom
