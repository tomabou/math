import NR15.Root.RectFound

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
variable (s : Stored K h e χ v)
    (l₀ : Stack.Lists l (S.image e)) (t₀ : Stack.Lists t (B.image e)) (q₀ : pending e T q)
local notation "trial" => tryRows v q l t

def extract (l : Stack) (q : Mem Bool) := Stack.takeIf q l l.1
def remove (l : Stack) (q : Mem Bool) := Stack.spread l q (fun _ => false)
def picked (v : Seed F) (l : Stack) := extract l (shade v)

theorem quick_extract : Quick F (fun s : Stack × Mem Bool => s.1.1)
    (fun s => extract s.1 s.2) :=
  Stack.paid_take (fun x => x) (by circuit)
    (show Fixed F (fun x : (Stack × Mem Bool) × ℕ => x.1.2 x.2) by circuit)
    (Quick.unit _) (fun _ => by simp)

theorem quick_remove : Quick F (fun s : Stack × Mem Bool => s.1.1)
    (fun s => remove s.1 s.2) :=
  Stack.pay_spread (show Fixed F (fun _ : (Stack × Mem Bool) × ℕ => false) by circuit)
    (by circuit) (by circuit) (Quick.unit _) (fun _ => by simp)

include s l₀

theorem extract_ok (q₀ : pending e T q) : Stack.Lists (extract l q) ((S ∩ T).image e) := by
  convert Chain.take_lists l₀ q using 1 <;> try rfl
  ext j
  constructor
  · intro w
    obtain ⟨k,m,rfl⟩ := mem_image.mp w
    exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_inter.mp m).1,(q₀ k).mpr (mem_inter.mp m).2⟩
  intro w
  obtain ⟨b,d⟩ := mem_filter.mp w
  obtain ⟨k,m,rfl⟩ := mem_image.mp b
  exact mem_image_of_mem _ (mem_inter.mpr ⟨m,(q₀ k).mp d⟩)

theorem mask_removed (a : pending e T q) : pending e (T \ S) (remove l q) := by
  intro i
  have d : e i ∈ support l ↔ i ∈ S := by rw [l₀.1]; simp [mem_image,s.inj.eq_iff]
  unfold remove
  by_cases w : i ∈ S
  · rw [Stack.spread_on (d.mpr w)]
    simp [w]
  rw [Stack.spread_off (mt d.mp w),a,mem_sdiff,and_iff_left w]

theorem pick_ok : Stack.Lists (picked v l) ((dark χ S).image e) := by
  convert Chain.take_lists l₀ (shade v) using 1 <;> try rfl
  ext j
  constructor
  · intro w
    obtain ⟨k,m,rfl⟩ := mem_image.mp w
    exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_filter.mp m).1,(s.color k).trans (mem_filter.mp m).2⟩
  intro w
  obtain ⟨b,d⟩ := mem_filter.mp w
  obtain ⟨k,m,rfl⟩ := mem_image.mp b
  exact mem_image_of_mem _ (mem_filter.mpr ⟨m,(s.color k).symm.trans d⟩)

omit l₀ in
theorem select_first (a : pending e T q) (m : T.Nonempty) :
    ∃ i ∈ T, (extract (source v) q).2 0 = e i := by
  have x := extract_ok s (S:=univ) s.all a
  rw [univ_inter] at x
  obtain ⟨i,p,b⟩ := mem_image.mp (x.get (by rw [x.2]; exact card_pos.mpr (m.image _)))
  exact ⟨i,p,b.symm⟩

end NR15.Root.Partition
