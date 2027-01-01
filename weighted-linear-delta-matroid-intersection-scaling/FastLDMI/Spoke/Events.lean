import FastLDMI.Spoke.Quota

open Matrix Finset LDMI
open scoped Matrix Classical
namespace FastLDMI.Spoke
open Scan Scan.State Star
noncomputable section

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {D : Data V K} {M : Model D} {s t : State V K} {i j k : V}
    {H : Finset V} {a : Option V} {d : Axis V} {l r : List V} {n m : ℕ}

theorem resolve_smaller (w : s.Valid M) (p : s.free D i) (x : s.earliest D i a) :
    quota D H (s.resolve i a) < quota D H s := by
  obtain ⟨u,e⟩ := w.resolve p x
  have y : ∃ j k, s.resolve i a = s.merge j k := by
    unfold State.resolve State.up
    dsimp only
    split_ifs <;> exact ⟨_,_,rfl⟩
  obtain ⟨j,k,l⟩ := y
  rw [l] at u e ⊢
  apply shrink (s := s) u _ _ rfl e
  · intro v m
    exact mem_filter.mpr ⟨mem_univ _,merge_off (mem_filter.mp m).2⟩
  apply card_le_card
  intro v m
  obtain ⟨i,_,rfl⟩ := mem_image.mp m
  simp only [State.merge,State.join]
  split
  · exact mem_image_of_mem _ (mem_univ k)
  · exact mem_image_of_mem _ (mem_univ i)

variable [DecidableEq K]

theorem todo_commit (D : Data V K) (s : State V K) (i : V) :
    (s.commit D i).todo = s.todo.erase i := by
  ext j
  by_cases h : j = i
  · simp [h,todo,stamp_new]
  simp [todo,stamp_old h,h]

theorem cost_commit (p : s.waits D i) : (s.commit D i).todo.card + 1 = s.todo.card := by
  rw [todo_commit,card_erase_add_one (show i ∈ s.todo from mem_filter.mpr ⟨mem_univ _,p.1⟩)]

theorem commit_same (n : i ∈ H) : quota D H (s.commit D i) = quota D H s := by
  have e : s.todo.erase i \ H = s.todo \ H := by
    ext x; simp;grind
  unfold quota
  rw [todo_commit,e]
  rfl

theorem commit_smaller (x : s.waits D i) (n : i ∉ H) :
    quota D H (s.commit D i) < quota D H s := by
  have e : s.todo.erase i \ H = (s.todo \ H).erase i := by ext; simp [and_assoc]
  have a : i ∈ s.todo \ H := mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,x.1⟩,n⟩
  unfold quota
  rw [todo_commit,e]
  exact Nat.add_lt_add_right (Nat.add_lt_add_right (card_lt_card (erase_ssubset a)) _) _

def Clear (D : Data V K) (H : Finset V) (s : State V K) :=
  ∀ i ∈ H, ¬s.waits D i

theorem smaller (w : s.Valid M) (p : Clear D H s) (e : s.Next D (some t)) :
    quota D H t < quota D H s := by
  cases e with
  | wake i m => exact wake_smaller w m
  | commit i m _ => exact commit_smaller m (fun n => p i n m)
  | resolve i a m j => exact resolve_smaller w m.2 j


end
end FastLDMI.Spoke
