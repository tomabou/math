import NR15.Root.HallPassage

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

variable {E J D H : Finset ℕ}

variable {k₀ d₀ : I → I} {i₀ j₀ p₀ q₀ : I} {S₀ T₀ U₀ X₀ Y₀ : Finset I}

variable (w : Passage K B h k₀ ρ d₀ S U T Z R V e t P)
include w


theorem Passage.back (m : j ∈ change P V e) :
    Back K h k₀ ρ R P e t j (reserve k₀ T e j) := by
  obtain ⟨z,d⟩ := mem_change.mp m
  obtain ⟨p,r⟩ := mem_inter.mp z
  refine ⟨d,fun _ a => w.guard_near r (w.split_first m a)
    (fun _ v b => w.apart_at _ p _ v (Ne.symm b)),?_⟩
  intro Q u
  have a : Crossing K B h k₀ ρ d₀ S (pieces P V e) T (e j).area Q :=
    ⟨w.route,w.bounded _ r,(w.valid _ r).closed,u⟩
  rw [← w.part z]
  refine ⟨_,_,a.weak,a.signal.1,a.signal.2,a.expand,?_,?_⟩
  · intro i b
    obtain ⟨l,t,rfl⟩ := mem_image.mp b
    obtain ⟨s,k,_⟩ := mem_filter.mp t
    exact w.block.localAt _ r _ (fun u =>
      (w.route.fork _ (mem_inter.mp s).1 k).2 (w.bounded _ r u))
  intro i b f n
  obtain ⟨l,t,rfl⟩ := mem_image.mp b
  obtain ⟨s,k,_⟩ := mem_filter.mp t
  rw [patchRow]
  split
  · rfl
  next u =>
    have q := (w.equalArea n (w.sub r)).resolve_right u
    rw [(w.route.fork _ (mem_inter.mp s).1 k).1.col,ite_eq_right (fun ee : out e f = l =>
      disjoint_left.mp q (w.atPin n) (ee.symm ▸ (mem_inter.mp s).2))]

theorem Passage.face (d : Moved K t R V P e v)
    (m : i ∈ change P V e) (n : j ∈ change P V e) (u : i ≠ j)
    (q : Unseen (reserve k₀ T e i) (K *ᵥ v i) x)
    (p : Unseen (reserve k₀ T e j) (K *ᵥ v j) y) : Hollow.link B x y = 0 := by
  have a := (mem_change.mp m).1
  have b := (mem_change.mp n).1
  obtain ⟨r,s⟩ := mem_inter.mp a
  obtain ⟨g,l⟩ := mem_inter.mp b
  exact (w.program.window w.selection a (w.back m).near).facing
    (w.program.window w.selection b (w.back n).near) (w.screen d w.flush)
    (fun e => u (congrArg Subtype.val (Sum.inl.inj e))) ((w.stock s).trans w.support)
    ((w.stock l).trans w.support) q p (fun _ _ y z =>
      w.guard s l (w.apart_at _ r _ g u) (w.split_first m y) (w.split_first n z))

end NR15.Root.Hall
