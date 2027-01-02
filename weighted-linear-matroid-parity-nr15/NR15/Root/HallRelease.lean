import NR15.Root.HallDivide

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


theorem Passage.ordinary_prior (g : Moved K t R V P e v) (q : j ∈ change P V e)
    (p : x ∈ resident (current k₀ T e P) (retained T e P V) (living k₀ T e P V))
    (u : Unseen (reserve k₀ T e j) (K *ᵥ v j) y) : Hollow.link B x y = 0 := by
  obtain ⟨i,m,_,a⟩ := p
  obtain ⟨r,s⟩ := w.post_shift m a
  have b := (mem_change.mp q).1
  have n := (mem_inter.mp b).2
  exact (w.program.window w.selection b (w.back q).near).prior (w.screen g w.flush) u
    ((w.stock n).trans w.support) (w.post_on m a) s (fun _ d =>
      w.guard (mem_retained.mp m).1 n (w.far m q) r (w.split_first q d))

theorem Passage.channel (g : Moved K t R V P e v)
    (r : motion K R V e t P E C) (s : H ⊆ survivors T e P R V)
    (a : ∀ i ∈ H, arrived K R V e t P C i) :
    Channel B k₀ (living k₀ T e P V) (retained T e P V) H (current k₀ T e P)
      (change P V e) (reserve k₀ T e) (fun i => K *ᵥ v i) := by
  refine ⟨fun _ m => w.stored (mem_inter.mp (mem_change.mp m).1).2,
    fun _ => w.far_reserve,?_,fun _ m _ p _ => w.ordinary_prior g m p,
    fun _ m _ n b _ _ => w.face g m n b,?_⟩
  · intro i p j q d
    obtain ⟨i₀,y⟩ := mem_inter.mp (mem_change.mp p).1
    have z := (mem_inter.mp (mem_change.mp q).1).1
    exact w.route.carry_apart (w.valid _ y).closed (w.apart_at _ i₀ _ z d)
  intro i p j q y d
  obtain ⟨_,u,b⟩ := w.saved (s p)
  have z := (mem_change.mp q).1
  have t := (mem_inter.mp z).2
  rw [current_out]
  exact w.transmit r w.flush (a _ p) u b z (w.back q) ((w.stock t).trans w.support)
    (w.stored t) g d

end NR15.Root.Hall
