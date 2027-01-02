import NR15.Root.HollowDelete

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Hollow
open NR53 NR15.Run Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur

variable {F I O J : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I] [Fintype J]
    [Fintype O] {K B : Matrix I I F} {S T U Q R : Finset I}
    {f g h x y a b c p z : I → F} {r : F} {i k : I}
    {v : J → I → F} {u : O → I → F} {d : J → F} {H : Matrix O J F}

variable {E : J → Finset I} {s : J → I → F}

/-- Physical Schur lifting in row orientation. -/
structure Shift (K : Matrix I I F) (Q : Finset I) (B : Matrix I I F) (S : Finset I)
    (x a : I → F) : Prop where
  live : On S x
  paid : On Q a
  zero : ∀ t, On Q t → link K (x+a) t = 0
  next : ∀ t, On S t → link K (x+a) t = link B x t

structure Flush (K : Matrix I I F) (Q : Finset I) (B : Matrix I I F) (S : Finset I) :
    Prop where
  prior : Alt K
  post : Alt B
  elim : Eliminated K Q B S

theorem Flush.lift (w : Flush K Q B S) (q : On S x) :
    ∃ a, Shift K Q B S x a := by
  obtain ⟨a,m,l,g⟩ := w.elim.lift x q
  refine ⟨a,q,m,fun t h => ?_,fun t h => ?_⟩
  · rw [link,w.prior.skew,dot_on (b:=0) h l,dotProduct_zero,neg_zero]
  rw [link,link,w.prior.skew,w.post.skew,dot_on h g]

theorem Shift.both (z : Shift K Q B S x a) (h : On S y) (q : On Q b) :
    link K (x+a) (y+b) = link B x y := by
  rw [link,mulVec_add,dotProduct_add,← link,← link,z.next y h,z.zero b q,add_zero]

theorem Shift.marks (z : Shift K Q B S x a) (p : Pile K Q u v H) (j : J) :
    link K x (v j) = (Hᵀ *ᵥ (-mark u a)) j := by
  have d := z.zero _ (p.supported j)
  rw [link,add_dotProduct,← link,← link,p.entry _ z.paid] at d
  rw [mulVec_neg,Pi.neg_apply]
  exact eq_neg_of_add_eq_zero_left d

def Clear (K : Matrix I I F) (Q : Finset I) (u : O → I → F) (x : I → F) :=
  ∀ t, On Q t → mark u t = 0 → link K x t = 0

theorem Shift.clear (z : Shift K Q B S x a) (p : Pile K Q u v H)
    (h : Half.Inject H) (y : ∀ j, mark u (v j) = 0)
    (c : Clear K Q u x) : Kernel K Q u a := by
  refine ⟨z.paid,neg_eq_zero.mp (Half.flip p.card h _ ?_),?_⟩
  · ext j
    rw [← z.marks p _,c _ (p.supported j) (y j)]; rfl
  intro t l e
  have d := z.zero _ l
  rw [link,add_dotProduct,← link,c _ l e,zero_add] at d
  rw [link,p.alt.skew,d,neg_zero]

end NR15.Root.Hollow
