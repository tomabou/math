import NR15.Root.HollowPull

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Hollow
open NR53 NR15.Run Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
variable {F I O J : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I] [Fintype J]
    [Fintype O] {K B : Matrix I I F} {S T U Q R : Finset I}
    {f g h x y a b p z : I → F} {r : F} {i k : I}
    {v : J → I → F} {u : O → I → F} {d : J → F} {H : Matrix O J F}

variable {E : J → Finset I} {s : J → I → F}

variable {j l : J}


theorem Window.hits (w : Window K U E s j) (c : Screen K Q B S E s u v H)
    (m : T ⊆ U) (l : U ⊆ S) (b : Flat B T)
    (v₀ : Hit B T (K *ᵥ v j) (emits B x)) (a₀ : Shift K Q B S x a) :
    Hit K (E j ∪ T) (s j) (emits K (x+a)) := by
  intro z h q d
  obtain ⟨r,y,t,n,rfl⟩ := on_split h.1
  refine w.annihilate c m l h q t n b v₀ ?_
  rw [emits_read]
  rw [emits_read,← link,add_comm r y,
    a₀.both (n.mono (m.trans l)) (t.mono (c.rooms.inside j))] at d
  exact d

theorem Window.transmit {owner : I → I}
    (w : Window K U E s j) (c : Screen K Q B S E s u v H)
    (l : U ⊆ S) (b : ∀ T, Live owner U T → Flat B T)
    (a₀ : Shift K Q B S x a)
    (q : ∀ T, Live owner U T → ¬Hit K (E j ∪ T) (s j) (emits K (x+a)))
    (m : y ∈ Space B owner U (K *ᵥ v j)) : link B x y = 0 := by
  rw [link,← emits_read]
  exact m _ (fun _ t h => q _ t (w.hits c t.1 l (b _ t) h a₀))

/-- The genuine lifted row may be replaced by another functional
which agrees on the old radical. -/
theorem reduce_test (m : ¬Hit K U f g)
    (a : ∀ z, Rad K U z → f ⬝ᵥ z = 0 → h ⬝ᵥ z = g ⬝ᵥ z) : ¬Hit K U f h := by
  exact fun e => m (fun z l q d => e z l q ((a z l q).trans d))

end NR15.Root.Hollow
