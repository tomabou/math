import NR15.Batch.Run

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.WP
open NR53 NR15.Run NR15.DP Finset
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {X Y Z : Type}
  {R V S P Q D E H U : Finset ℕ} {A : Columns F}
  {a b c d v w : Col F} {i j k l m n : ℕ} {x y t : F}
  {h u : ℕ} {s r : ℕ → ℕ} {γ χ : ℕ → Bool} {β η : Bool}


open Run.Flow Atlas
variable {B : ℕ} {chan : Channel F Z} {conf : Source.Params} {z z' : Z}
  {p q o : Atlas R V A} {root : ℕ} {r₀ r₁ : Reply F} {L W : List (Action F)}
  {act₀ : Action F} {x₁ x₂ : Head F} {pair : Duo F}
variable {T : Caps} {C : Cut V R A}
variable {mn mx k' i' j' : ℕ} {rows : Rows} {d₀ : Heap} {ref₀ ref₁ : Ref F}
  {v₀ : Vector F} {μ : Span} {sens : Sensor F X} {base : X}

open Back (Film Shape Index Job idOf key lazy fillHead)
open Line
namespace Batch
variable {M : Model R V A} {D₀ D₁ D₂ : Level M} {o₁ o₂ : Atlas R V A}
  {s₀ s₁ : Front.State F X} {f₀ f₁ f₂ : Film F}

variable {a₀ a₁ a₂ : Log F}
variable {box : Station D₀ Z Y} {u₀ u₁ u₂ : Y}
variable {J : Zone D₀ X} {g : Front.Book R V A sens} {idx idx₁ idx₂ : Index F}
variable {w₀ w₁ w₂ w₃ w₄ : Point M Y} {deck : Deck F} {l₀ l₁ l₂ : List (Job F)}
  {tariff : Rate (Back.State F X)}
variable {P₀ : Type} {fuel : P₀} {rate₀ δ : ℝ}
  {m₀ m₁ m₂ : Msg F} {G₀ G₁ G₂ : Finset ℕ}
  {z₀ z₁ z₂ : Z × Hub F}
open Pass (Cache CacheChan warmTable pairAt loadCost storeAt openOne reserveHot)

variable {clk : Mode} {cfg : Params} {loader : Bool → ℕ → Vector F}
  {tags tags' : Marks P₀} {pg pg' : Page F}


abbrev Double (Y : Type) := Finset ℕ × Finset ℕ × Y

def layer (J : Zone D₀ X) (e : Station D₀ Z Y) :
    Station D₀ (Double Z) (Double Y) where
  see := fun v => (v.1,v.2.1,e.see v.2.2)
  log := fun v => e.log v.2.2
  sound := fun p v => e.sound p v.2.2
  cover := fun p T v => e.cover p T v.2.2
  budget := fun p o T v => e.budget p o T v.2.2 + reserveHot J T v.1 + reserveHot J T v.2.1

theorem paid_both (s : Seek J p (box.log u₀) f₀ f₁ a b) (h : Present R a)
    (v : q.key (name (J.head f₀)) = q.key (name (J.head f₁)))
    (r : box.Fail p q u₀ u₁ (J.head f₀) (J.head f₁) n) (G H : Finset ℕ) :
    (layer J box).paid J p q (G,H,u₀) (added J G f₀,added J H f₁,u₁)
      f₀ f₁ a (time J G f₀ + (time J H f₁ + n)) := by
  intro o T y t u d
  have x := d.2.1 h
  have z : M.allow o T (name (J.head f₁)) := by
    change M.allow o T (D₀.key (idOf f₁))
    rw [←s.dest.named];exact d.2.2
  obtain ⟨g,pr⟩ := r o T y t u ⟨⟨d.1,x⟩,White.alias z (y.link v.symm)⟩
  refine ⟨g,?_⟩
  have a₁ := earns s.source d.1 G
  have a₂ := earns s.dest.toExport x H
  dsimp only [layer,Line.delivery,ite_eq_left h,Station.cost] at pr ⊢
  rw [add_mul,add_mul]
  change n*M.scale + _ ≤ box.budget p o T u₀ +
    (Line.fare D₀ (box.log u₀) (idOf f₀) (idOf f₁) + 32*M.scale) at pr
  rw [ite_eq_left h];omega

theorem paid_one (s : Seek J p (box.log u₀) f₀ f₁ a b) (h : ¬Present R a)
    (r : Behavior chan box) (z : box.Ok p u₀) (w : Apart D₀.start p q)
    (G H : Finset ℕ) :
    (layer J box).paid J p q (G,H,u₀) (added J G f₀,H,u₀) f₀ f₁ a (time J G f₀) := by
  intro o T _ _ u d
  refine ⟨u,?_⟩
  have x := r.cheaper z w o T
  have y := earns s.source d.1 G
  dsimp only [layer,Line.delivery,ite_eq_right h];omega

theorem won_both (s : Seek J p (box.log u₀) f₀ f₁ a b)
    (r : box.Won p q u₀ (J.head f₀) (J.head f₁) a b n) (G H : Finset ℕ) :
    (layer J box).Won p q (G,H,u₀) (J.head f₀) (J.head f₁) a b
      (time J G f₀ + (time J H f₁ + n)) := by
  intro o T y t u d price
  have pr := r o T y t u d price
  have a₁ := earns s.source d.1 G
  have a₂ := earns s.dest.toExport d.2 H
  dsimp only [layer,Station.cost] at pr ⊢
  rw [add_mul,add_mul]
  omega

theorem handling (c : Correct J loader) (r : Behavior chan box) (fuel : P₀) :
    Handling J (stack J fuel loader chan) (layer J box) := by
  refine ⟨channel_laws (channel_laws r.laws),?_,fun x => r.later x,?_,?_⟩
  · intro p v x
    exact channel_relay (channel_relay (r.passive x) _) _
  · intro p q v x t o T
    exact Nat.add_le_add_right (Nat.add_le_add_right (r.cheaper x t o T) _) _
  rintro p ⟨G,H,u⟩ x y a b r₀ L root x₀ s d
  change Seek J p (box.log u) x y a b at s
  change box.Ok p u at x₀
  by_cases h : Present R a
  · rcases r.compare x₀ (s.ask h) d with ⟨q,v,t,k,w,e,f,z,m,l,pr⟩|⟨q,v,t,k,w,e,f,pr⟩
    · refine .inl ⟨q,(added J G x,added J H y,v),t,_,
        pass_both c s.source s.dest.toExport h w G H fuel,e,?_,z,m,?_,paid_both s h f pr G H⟩
      · rw [s.source.named,s.dest.named];exact f
      rw [updated,ite_eq_left h];exact l
    exact .inr ⟨q,(added J G x,added J H y,v),t,_,
      pass_both c s.source s.dest.toExport h w G H fuel,e,f,won_both s pr G H⟩
  have m := s.dead h
  have n := s.dest.agree
  obtain ⟨q,v,w,t,g⟩ := (r.passive x₀).combine d M.dag s.source.number s.dest.number s.dest.live m n
  obtain ⟨a₁,a₂⟩ := connected g m n s.dest.live D₀.start
  refine .inl ⟨q,(added J G x,H,u),v,_,pass_empty c s.source s.dest.toExport h w G H fuel,
    a₁,g.2.1,t,r.later x₀ a₂,?_,paid_one s h r x₀ a₂ G H⟩
  rw [updated,ite_eq_right h];rfl

end Batch
end NR15.WP
