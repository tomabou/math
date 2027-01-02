import NR15.Root.LooseFamily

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
    {i j k : I} {m n : ℕ} {A C : Inventory F} {q : Mem Bool} {D : Mem F}

variable (s : Stored K h e χ v)
    (l₀ : Stack.Lists l (S.image e)) (t₀ : Stack.Lists t ((dark χ univ).image e))
    (q₀ : pending e T q) (g : Graded K χ Bool.not) (pr : Graded K p Neg.neg)

variable {y : Wins} {keys : Mem Stack}
  (a : Stars K h) (closed : AllOrNone h S) (sub : S ⊆ T)
  (ok : ∀ i ∈ S, FreeAt K h χ T i)
  (groups : ∀ i, Stack.Lists (keys (e i)) ((kids h i).image e))

local notation "hits" => detect (tryRows v q l t)
local notation "heads₀" => S.filter fun j => h j = j

def headTape (v : Seed F) (l : Stack) := extract l (fun j => decide (up v j = j))
def blankLabel (F : Type) [Field F] : Label F := (Stack.zero,false,0,fun _ => 0)
def listTape (y : Wins) (keys : Mem Stack) (D : Mem F) (u : Stack) : Inventory F :=
  (u.1,tab (blankLabel F) u.1 (fun j => tag y keys D (u.2 j)))

def writeLoose (v : Seed F) (l t : Stack) (q : Mem Bool) (keys : Mem Stack) :=
  let y := detect (tryRows v q l t)
  listTape y keys (measured v l y) (headTape v l)

include s l₀ t₀ q₀ g pr a closed sub ok groups
theorem written (n : ℕ) : ∃ L, Listed K h e χ p n T L (T \ S) (writeLoose v l t q keys) := by
  obtain ⟨u,r,y,b⟩ := head_stack s l₀
  have t : pendingKids h u = S := by
    ext i
    simp only [pendingKids,mem_filter,b,mem_univ,true_and,a.idem,and_true]
    exact ⟨fun m => closed _ m _ (a.idem _).symm,fun m => closed _ m _ (a.idem _)⟩
  have yt : ∀ i ∈ u, kids h i ⊆ T := by
    intro i m j r
    apply sub
    rw [← t]
    exact mem_filter.mpr ⟨mem_univ j,by rw [(mem_filter.mp r).2]; exact m⟩
  obtain ⟨o,d,f⟩ := loose_family s l₀ t₀ q₀ g pr a closed sub ok y (fun i => (b i).mp)
    (U:=T) yt (Subset.refl _) n
  rw [t] at o
  refine ⟨_,o,⟨r.1.trans (List.length_map _).symm,?_⟩,d,f⟩
  intro i m
  rw [List.length_map] at m
  dsimp only [writeLoose,listTape,headTape]
  rw [List.getElem_map,tab_in _ _ (m.trans_eq r.1.symm),r.2 i m]
  exact actual_tag groups

end NR15.Root.Partition
