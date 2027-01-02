import NR15.Line.Reply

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

theorem reward (e : At J g box root L w₀)
    (s : Signal J w₀.map (box.log w₀.base) f₀ f₁ a b)
    (x : idOf f₀ ∈ g.domain) (d : idOf f₁ ∈ g.domain)
    (y : ¬same J.cfg.tall w₀.row f₀ f₁)
    (hit : Strike sens J tariff chan box deck w₀ l₀ q root L a b (1+k)) (step : w₀.map.Next q)
    (p₀ : box.Won w₀.map q w₀.base (J.head f₀) (J.head f₁) a b k) :
    Reward J g box f₀ f₁ a b w₀ q (1+k) := by
  refine ⟨step,?_⟩
  intro o T w r v z t h
  obtain ⟨P,u⟩ := hit.hit
  have m := step.trans w
  have l := Award.full h M.dag M.heads (Patron.funds r) u s.source.low
    ((s.some u.live).agree.later m)
  have n := Award.full (Award.swap h) M.dag M.heads (Patron.funds r) u.swap
    s.right.low (s.right.agree.later m)
  have t := fee_won e s x d y p₀ w r v (z.complete s.source l)
    (t.complete s.right.toExport n) h
  unfold extraAt;omega

theorem Directory.same (e : Directory J g a₀ p idx)
    (t : Export J f₀ a) (v : Export J f₁ b) (j : idOf f₀ ∈ g.domain)
    (k : idOf f₁ ∈ g.domain) (u : Back.same J.cfg.tall idx f₀ f₁) :
    p.key (key f₀) = p.key (key f₁) := by
  rw [t.named,v.named,←J.serial,←J.serial];exact e.sent.equate j k u

theorem Lab.compare (h₀ : Lab J g chan box tariff) (e : At J g box root L w₀)
    (s : Signal J w₀.map (box.log w₀.base) f₀ f₁ a b)
    (x : idOf f₀ ∈ g.domain) (d : idOf f₁ ∈ g.domain)
    (deck : Deck F) (l : List (Job F)) :
    (∃ w k, March sens J tariff chan box deck w₀ (testPair f₀ f₁ :: l) w l k ∧
      Compared J g box root L f₀ f₁ a b w₀ w k) ∨
    (∃ q k, Strike sens J tariff chan box deck w₀ (testPair f₀ f₁ :: l) q root L a b k ∧
      Reward J g box f₀ f₁ a b w₀ q k) := by
  by_cases v : same J.cfg.tall w₀.row f₀ f₁
  · have t := e.dir.same s.source s.right.toExport x d v
    refine .inl ⟨w₀,1,h₀.sameStep v l deck,e,fun _ => .refl _,t,
      ⟨s.right.toTarget,by_contra fun u => (s.active u).2 t⟩,s.agree (.refl _) t,?_⟩
    intro o T _ _ q _ _ _ _
    refine ⟨q,?_⟩;rw [margin_same v];omega
  rcases h₀.dispatch e s x d v deck l with ⟨w,k,z,r⟩|⟨q,k,z,m,r⟩
  · exact .inl ⟨_,_,z,r.compare s (fun u => v (congrArg (Heap.label J.cfg.tall w₀.row.1) u)) v⟩
  exact .inr ⟨_,_,z,reward e s x d v z m r⟩

end Line
end NR15.WP
