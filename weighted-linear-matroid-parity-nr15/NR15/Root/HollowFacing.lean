import NR15.Root.HollowWindow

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


theorem Shift.face (k : Shift K Q B S x a) (l : On S y) (q : On Q p) :
    link K (x+a) (y-p) = link B x y := by
  rw [link,mulVec_sub,dotProduct_sub,← link,← link,k.next y l,k.zero _ q,sub_zero]

theorem Window.prior (w : Window K U E s j) (c : Screen K Q B S E s u v H)
    (m : Unseen U (K *ᵥ v j) y) (n : U ⊆ S) (q : On S x) (t : Clear K Q u x)
    (h : ∀ z, Unseen (E j ∪ U) (s j) z → link K x z = 0) : link B x y = 0 := by
  obtain ⟨p,r,g,b⟩ := w.correction c m
  obtain ⟨a,k⟩ := c.step.lift q
  obtain ⟨d,rfl⟩ := c.rooms.span c.model.alt c.ray c.flat (k.clear c.model c.reg c.blind t)
  rw [← k.face (m.1.mono n) (r.mono (c.rooms.inside j)),link,add_dotProduct,
    ← link,h _ g,c.step.prior.skew,← link,mixed_right c.model.alt,
    show (fun i => link K (y-p) (v i)) = 0 from funext b,dotProduct_zero,neg_zero,add_zero]

theorem Screen.other (c : Screen K Q B S E s u v H) (m : Shift K Q B S x a)
    (q : On Q p) (b : Silent K v (x-p))
    (h : ∀ t, Unseen (E l) (s l) t → link K (x-p) t = 0) :
    ∃ r : F, trim (E l) (a+p) = r • v l := by
  have u₀ := m.paid.add q
  have z₀ := c.shifted m q b
  refine (c.ray l).gen _ ?_ (c.rooms.each _ u₀ z₀ l)
  rcases c.flat l with y|y
  · obtain ⟨t,r,g⟩ := (c.ray l).witness y
    refine rad_of_unseen c.model.alt (trim_on _ _) (fun y w => ?_) r g
    have s₁ := m.zero y (w.1.mono (c.rooms.inside l))
    rw [show x+a=(x-p)+(a+p) by abel,link,add_dotProduct,← link,h _ w,zero_add] at s₁
    rw [← c.rooms.focus u₀ z₀ w,link,c.step.prior.skew,s₁,neg_zero]
  exact unit_rad c.model.alt y.1 (trim_on _ _)

theorem Window.facing (w : Window K U E s j) (t : Window K T E s l)
    (c : Screen K Q B S E s u v H) (n : j ≠ l) (a : U ⊆ S) (b : T ⊆ S)
    (m : Unseen U (K *ᵥ v j) x) (q : Unseen T (K *ᵥ v l) y)
    (h : ∀ x y, Unseen (E j ∪ U) (s j) x → Unseen (E l ∪ T) (s l) y →
      link K x y = 0) : link B x y = 0 := by
  obtain ⟨p,r,g,d⟩ := w.correction c m
  obtain ⟨z,i,e,m₀⟩ := t.correction c q
  obtain ⟨k,f⟩ := c.step.lift (m.1.mono a)
  have u₀ := f.paid.add (r.mono (c.rooms.inside j))
  have z₀ := c.shifted f (r.mono (c.rooms.inside j)) d
  obtain ⟨r₀,y₀⟩ := c.other (l:=l) f (r.mono (c.rooms.inside j)) d
    (fun _ h => w.aside l n.symm _ _ g h)
  have h₁ : link K (k+p) (y-z) = 0 := by
    rw [link,c.step.prior.skew,← link,t.focus c.rooms u₀ z₀ e]
    rw [y₀,link,mulVec_smul,dotProduct_smul,← link,m₀ l,smul_zero,neg_zero]
  rw [← f.face (q.1.mono b) (i.mono (c.rooms.inside l)),
    show x+k = (x-p)+(k+p) by abel,link,add_dotProduct,← link,← link,h _ _ g e,h₁,add_zero]

end NR15.Root.Hollow
