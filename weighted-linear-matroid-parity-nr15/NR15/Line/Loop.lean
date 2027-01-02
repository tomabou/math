import NR15.Line.Join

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

open Back
namespace Line
variable {M : Model R V A} {D₀ D₁ D₂ : Level M} {o₁ o₂ : Atlas R V A}
  {s₀ s₁ : Front.State F X} {f₀ f₁ f₂ : Film F}

variable {a₀ a₁ a₂ : Log F}
variable {box : Station D₀ Z Y} {u₀ u₁ u₂ : Y}
variable {J : Zone D₀ X} {g : Front.Book R V A sens} {idx idx₁ idx₂ : Index F}
variable {w₀ w₁ w₂ w₃ w₄ : Point M Y} {deck : Deck F} {l₀ l₁ l₂ : List (Job F)}
  {tariff : Rate (Back.State F X)}

namespace Trip

variable (tr : Trip J g box s₀ f₀ f₁ a b i k w₀ root L)
include tr

theorem firstSuccess (v : Match J g) (e : Descend J g w₀ s₀ a i k j m f₀ f₁)
    (r : Found J g box f₁ c b j (w₀.change r₀) q n) :
    Rewarded J g box f₁ a b i k w₀ q (ticks J k (m+1)+1+n) := by
  refine ⟨r.next,?_⟩
  intro o T h w f s _ y award _ d
  have t : Award R V A g.old g.color T h a b := by rw [v.old,v.col];exact award
  have low := y.index (mem_pane.mp e.place).1 e.hit
  have u : Award R V A g.old g.color T j c b :=
    ((tr.touch v e).later r.next).award r.agree t low.le
  rw [v.old,v.col] at u
  have a₁ := r.paid _ _ w f s u d
  have z := levelFee_ge J (box.log w₀.base) i (idOf f₁) a
  have c := ticks_fee J (show m+1 ≤ k from e.dec)
  have a₂ := frozen_mono (idx:=w₀.row) (J:=J) (T:=T) (show j+1 ≤ i from e.low)
  rw [purse_change] at a₁;dsimp only [Point.change] at a₁
  simp only [reportAt,add_mul,one_mul]
  omega

omit tr in
theorem loop {f₀ : Film F} {a : Col F} {i k : ℕ} {w₀ : Point M Y} {L : List (Action F)}
    (tr : Trip J g box s₀ f₀ f₁ a b i k w₀ root L) (h₀ : Lab J g chan box tariff) (deck : Deck F) (l : List (Job F)) :
    Route J g chan box tariff s₀ f₀ f₁ a b i k w₀ root L deck l := by
  cases eq : pos sens J s₀ w₀.row f₀ f₁ k with
  | zero => exact tr.close h₀ eq deck l
  | succ m =>
    obtain ⟨j,e⟩ := tr.descent h₀.mat eq
    obtain ⟨r,w,u⟩ := tr.nextStep h₀ eq e.loc deck l
    have y := tr.childAt e u
    let lst := back F :: back F :: stepJob s₀ m f₀ f₁ :: l
    have g₀ : Excursion J g chan box tariff s₀ f₁ b i j (chief s₀ j)
        (w₀.change r) root (L ++ [Atlas.take F j] ++ [pairAct F j]) deck lst := by
      cases h : active (w₀.change r).row (chief s₀ j) with
      | true => exact y.anchored h₀ h deck lst
      | false =>
        refine y.novel h₀ h deck lst ?_
        have bound : chief s₀ j < i := y.lt
        exact (y.start h₀.mat h).loop h₀ deck _
    rcases g₀ with ⟨z,n,t,v⟩|⟨q,n,c,t,v⟩
    · obtain ⟨r₁,a₁,b₁⟩ := h₀.rewind v.ready deck (stepJob s₀ m f₀ f₁ :: l)
      have ct := (w.chain t h₀.port.laws).chain a₁ h₀.port.laws
      have m₁ := v.restore b₁
      have dec : m < k := e.dec
      rcases (tr.resumed h₀.mat e m₁).loop h₀ deck l with ⟨t,n,z,r⟩|⟨q,n,z,r⟩
      · exact .inl ⟨t,_,ct.chain z h₀.port.laws,m₁.end e r⟩
      exact .inr ⟨q,_,z.extend ct h₀.port.laws,m₁.strike e r z tr.pending.agree⟩
    have hit := (t.extend w h₀.port.laws).lift (W:=L) (c:=a) (d:=b)
      (fun _ h => ((tr.touch h₀.mat e).later v.next).up h v.agree)
    exact .inr ⟨q,_,hit,tr.firstSuccess h₀.mat e v⟩
termination_by (i,k)
decreasing_by all_goals first | exact Prod.Lex.left _ _ (by assumption) | exact Prod.Lex.right _ (by assumption)
end Trip

end Line
end NR15.WP
