import NR15.Root.HollowShift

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

def Silent (K : Matrix I I F) (v : J → I → F) (x : I → F) := ∀ j, link K x (v j) = 0

/-- A solved contact test and the physical Schur complement that results from it. -/
structure Screen (K : Matrix I I F) (Q : Finset I) (B : Matrix I I F) (S : Finset I)
    (E : J → Finset I) (s : J → I → F) (u : O → I → F) (v : J → I → F)
    (H : Matrix O J F) : Prop where
  step : Flush K Q B S
  model : Pile K Q u v H
  rooms : Rooms K Q E s u
  reg : Half.Inject H
  ray : ∀ j, Ray K (E j) (s j) (v j)
  flat : ∀ j, Flat K (E j) ∨ UnitTip (E j) (s j)

variable (c : Screen K Q B S E s u v H)
include c

theorem Screen.blind (j : J) : mark u (v j) = 0 :=
  c.rooms.own _ _ ⟨(c.ray j).rad.1,(c.ray j).orth⟩

theorem Screen.mute (m : Clear K Q u x) : Silent K v x :=
  fun j => m _ (c.model.supported _) (c.blind j)

theorem Screen.shifted (l : Shift K Q B S x a) (m : On Q p)
    (t : Silent K v (x-p)) : mark u (a+p) = 0 := by
  apply Half.flip c.model.card c.reg
  ext j
  rw [← c.model.entry _ (l.paid.add m)]
  have y := l.zero _ (c.model.supported j)
  have z := t j
  rw [link,sub_dotProduct,sub_eq_zero] at z
  rwa [link,add_dotProduct,z,add_comm,← add_dotProduct] at y

theorem Screen.same (h : On S x) (l : On S y)
    (m : Clear K Q u x) (t : Silent K v y) : link B y x = link K y x := by
  obtain ⟨a,k⟩ := c.step.lift h
  obtain ⟨d,rfl⟩ := c.rooms.span c.model.alt c.ray c.flat (k.clear c.model c.reg c.blind m)
  rw [link,c.step.post.skew,← link,← k.next y l,link,c.step.prior.skew,← link,
    link,mulVec_add,dotProduct_add,← link,← link,mixed_right c.model.alt,show (fun j => link K y (v j)) = 0 from funext t,
    dotProduct_zero,add_zero,neg_neg]

end NR15.Root.Hollow
