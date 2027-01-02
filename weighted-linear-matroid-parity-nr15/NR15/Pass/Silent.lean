import NR15.Pass.Quiet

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

open Line
namespace Pass
open Back (Film idOf ink key anchor active Carries ClearFilm Warm Settings Index Ready Shape reserve)
variable {M : Model R V A} {D₀ D₁ D₂ : Level M} {o₁ o₂ : Atlas R V A}
  {s₀ s₁ : Front.State F X} {f₀ f₁ f₂ : Film F}

variable {a₀ a₁ a₂ : Log F}
variable {box : Station D₀ Z Y} {u₀ u₁ u₂ : Y}
variable {J : Zone D₀ X} {g : Front.Book R V A sens} {idx idx₁ idx₂ : Index F}
variable {w₀ w₁ w₂ w₃ w₄ : Point M Y} {deck : Deck F} {l₀ l₁ l₂ : List (Front.Job F)}
  {tariff : Rate (Back.State F X)}
variable {s₂ s₃ s₄ : Front.State F X} {result : Measure.Answer F}
  {ρ₀ : Rate (Front.State F X)} {m₀ m₁ : Msg F} {G₀ G₁ G₂ G₃ : Finset ℕ}
  {stack stack₁ stack₂ : Back.Context F} {u₃ : Y}
variable {via : CacheChan F Z} {z₀ z₁ z₂ : Z × Hub F}
  {mask₀ mask₁ : Caps → Prop} {seat : ℕ → Z × Hub F}
open Front (Book Fit Chief Query Step Sync Advance Order Tree Group Process Sent InClass
  minId upper lower standing childJobs trial jobs give refund ask proc connect repeatJob finish
  endCall nextCall labor allowance advanceSkip)
open Measure (row reverse trim secondVal)


theorem Muted.ask (ord : Front.Order g s₀ i j)
    (e : Muted J g via ρ₀ seat s₀ (upper s₀ i j) (lower s₀ i j)
      (g.target (upper s₀ i j)) (g.weight (upper s₀ i j)) s₁ (Grant J g p (upper s₀ i j) u))
    (h : Curtain J g chan via seat)
    (v : Sync g s₀ p) (x : p.key (g.tag i) = p.key u) (y : p.key (g.tag j) = p.key u)
    (a : ℕ) (d : ℕ) (l : List (Front.Job F)) :
    Shade J g via ρ₀ seat s₀ (Front.ask F i j :: l) (d+1) (finish s₀ s₁ i j) l (d+1)
      (Grant J g p a u)
      (allowance g s₀ (upper s₀ i j) (g.weight (upper s₀ i j)) s₁ + 6*g.amt) := by
  have m := fun T => fun z : Grant J g p a u T => Proofs.order h.mat ord v x y z
  have t : Shade J g via ρ₀ seat s₀ (Front.ask F i j :: l) (d+1) s₀
      (jobs s₀ i j (upper s₀ i j) (lower s₀ i j) l) (d+1) (Grant J g p a u) g.amt := by
    intro G
    obtain ⟨U,n,w,b,_⟩ := h.cache.warm h.mat ord.fit ord.top.mem (seat (d+1)) G
      (mask₀:=Grant J g p a u) (fun T h _ => (m T h).1)
    refine ⟨U,_,Front.test_step h.cache.laws ord.sep w,?_⟩
    have r := b.localFee 1;rw [add_zero,one_mul,←h.mat.scale] at r;exact r
  rw [jobs,ord.fit.target,ord.fit.weight] at t
  have r := ((t.chain h.give h).chain h.give h).chain
    ((e d _).weaken (fun T v => (m T v).2) le_rfl) h
  have z : Shade J g via ρ₀ seat s₁ (connect F (upper s₀ i j) (lower s₀ i j) ::
      refund F :: refund F :: l) (d+1) (finish s₀ s₁ i j) (refund F :: refund F :: l)
      (d+1) (Grant J g p a u) g.amt := by
    apply Shade.tick h
    intro G
    exact Front.weld_step (h.cache.mask h.mask G (m₀:=WP.weld F
      (Front.keyAt s₁ (upper s₀ i j)) (Front.keyAt s₁ (lower s₀ i j)))
      (k:=d) (by change 1 ≠ 8;decide) rfl)
  exact ((((r.chain z h).chain h.refund h).chain h.refund h)).more (by omega)

theorem silent (h : Curtain J g chan via seat) (t : Front.Tree g s₀ i j a ref₀ k s₁)
    (e : Sync g s₀ p) (q : InClass g p j a u) :
    Quiet J g via ρ₀ seat s₀ i j ref₀ k s₁ (Grant J g p i u) := by
  induction t with
  | @leaf s i j a f k r w t =>
    intro d l
    rw [← w.eq]
    unfold childJobs
    dsimp only
    rw [ite_eq_right (by simp [t])]
    refine ⟨_,h.endCall,?_⟩
    exact Nat.le_trans (by omega) w.cash
  | @rev s i j a f k r t z w x v y ih₁ ih₂ =>
    have m := w.force e q
    have c := w.order.enter e m q.1
    have t' := ((x.bypass e c).close w.order e m q.1).sync
    have k' : InClass g p (minId (finish s t (row r) j) (row r)) a u :=
      ⟨(t'.equal _ v.order.a).trans m,q.2⟩
    intro d l
    rw [← w.eq]
    let L := Front.post (endCall F) :: l
    let B := Front.post (nextCall F) :: repeatJob i (row r) f (Measure.left r) :: L
    have a := ((ih₁ e c).mute h x.query c.1).ask w.order h e m q.1 i d B
    have b := ((ih₂ t' k').mute h y.query k'.1).borrow (j:=row r) h d L
    have u' := ((a.chain h.next h).chain b h).chain h.endCall h
    unfold childJobs
    dsimp only
    rw [ite_eq_left w.forked,ite_eq_left w.rev]
    exact ⟨_,u',le_trans (Nat.le_add_right _ _) (w.cash x.advance y.advance)⟩
  | @fwd s i j a f k r t z w x v y ih₁ ih₂ =>
    obtain ⟨m,c⟩ := w.forced e q
    have t' := (x.bypass e c).sync
    have ord := w.order v
    have k' := ord.enter t' m q.1
    intro d l
    rw [← w.eq]
    let L := Front.post (endCall F) :: l
    let B := Front.post (nextCall F) :: ask F (row r) j :: L
    have a := ((ih₁ e c).mute h x.query c.1).borrow (j:=row r) h d B
    have b := ((ih₂ t' k').mute h y.query k'.1).ask ord h t' m q.1 i d L
    have u' := ((a.chain h.next h).chain b h).chain h.endCall h
    unfold childJobs
    dsimp only
    rw [ite_eq_left w.forked,ite_eq_right (by simp [w.fwd])]
    exact ⟨_,u',le_trans (Nat.le_add_right _ _) (w.cash v y.advance)⟩

end Pass
end NR15.WP
