import NR15.Root.HallFind

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Hall
open NR53 NR15.Run NR15.Root.Hollow NR15.Root.Fieldwork Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
variable {I F : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {K B : Matrix I I F} {P V R : Finset ℕ} {A C : Columns F} {a b c d : Col F}
    {v : ℕ → I → F} {Y : ℕ → Finset I} {t : Bool → I}
    {S T U Q X Z : Finset I} {i j k : ℕ} {l m r : I} {α β : Bool}
    {x y z g f : I → F} {h : I → I} {ρ : I → ℕ}
    {L M N : Flag.Sequence I F} {u : Flag.Note I F}

variable {o : Role I F} {e : ℕ → Role I F}
open Role

variable {E J D H : Finset ℕ} (y₀ : File K h ρ S U R V e)

structure Slate (e : ℕ → Role I F) (V J : Finset ℕ) (X : Finset I) (H : Finset ℕ) : Prop where
  sub : H ⊆ V
  apart : Separated e H
  tuned : ∀ k ∈ H, Tuning e J X k
  meets : ∀ k ∈ H, (X ∩ (e k).area).Nonempty
  covers : ∀ i ∈ V, (X ∩ (e i).area).Nonempty → ∃ k ∈ H, (e k).area = (e i).area

include y₀

theorem File.slate (d : Seed h ρ V e J X) (x : Path.Choice h id X) :
    ∃ H, Slate e V J X H := by
  let W := (V.image (fun i => (e i).area)).filter (fun T => (X ∩ T).Nonempty)
  have a (T : Finset I) : ∃ k, T ∈ W → k ∈ V ∧ (e k).area = T ∧ Tuning e J X k := by
    by_cases m : T ∈ W
    · obtain ⟨p,r⟩ := mem_filter.mp m
      obtain ⟨i,t,rfl⟩ := mem_image.mp p
      obtain ⟨k,u,g,y⟩ := y₀.find d x t r
      exact ⟨k,fun _ => ⟨u,g,y⟩⟩
    exact ⟨0,fun w => False.elim (m w)⟩
  choose c h using a
  refine ⟨W.image c,?_,?_,?_,?_,?_⟩
  · intro j p
    obtain ⟨T,m,rfl⟩ := mem_image.mp p
    exact (h _ m).1
  · intro j p k q n
    obtain ⟨T,m,rfl⟩ := mem_image.mp p
    obtain ⟨U,w,rfl⟩ := mem_image.mp q
    exact (y₀.equalArea (y₀.sub (h _ m).1) (y₀.sub (h _ w).1)).resolve_right fun u =>
      n (congrArg c ((h _ m).2.1.symm.trans (u.trans (h _ w).2.1)))
  · intro j p
    obtain ⟨T,m,rfl⟩ := mem_image.mp p
    exact (h _ m).2.2
  · intro j p
    obtain ⟨T,m,rfl⟩ := mem_image.mp p
    rw [(h _ m).2.1]
    exact (mem_filter.mp m).2
  intro i p r
  have m : (e i).area ∈ W := mem_filter.mpr ⟨mem_image.mpr ⟨_,p,rfl⟩,r⟩
  exact ⟨_,mem_image_of_mem c m,(h _ m).2.1⟩

end NR15.Root.Hall
