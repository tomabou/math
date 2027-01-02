import NR15.Pass.Flash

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

variable {feed : Feed F X Z} {r₂ r₃ : Reply F}
  {fr : Back.Frame F} {b₀ b₁ b₂ : List (Back.Job F)}
  {e₀ e₁ e₂ : Back.State F X} {z₃ z₄ : StageB F X Z × Hub F}
variable {frames frames₁ frames₂ : List (Back.Frame F)}
  {l₃ l₄ : List (Front.Job F)}
variable {act₁ act₂ : Action F} {f₃ f₄ f₅ : Film F} {i₀ i₁ i₂ i₃ k₀ k₁ k₂ k₃ : ℕ}
open Measure (coeff split cut child left)
open Back (fed)
variable {fr₀ fr₁ : Back.Frame F}

namespace Issued
variable (e : Issued J g box w₀ stack G₀ s₀ i j a ref₀ k root L result f₀)
include e

theorem double (h : Engine J g chan box tariff feed)
    (x : active w₀.row i = true) (y : active w₀.row j = true) :
    Outcome J g box feed w₀ stack G₀ s₀ i j a root L result := by
  obtain ⟨b,xb,mb,hb,ab⟩ := e.minor y
  obtain ⟨c,xc,mc,hc,ac⟩ := e.major x
  obtain ⟨r,t,u⟩ := e.insert h (e.both x y)
  obtain ⟨r',t',v⟩ := h.toLab.postStep u (reserve (key (fed g j)) (fed g j)) (stack,1)
    [Back.testPair (anchor w₀.row i) (anchor w₀.row j),Back.back F,Back.back F]
  have base := t.chain t' h.port.laws
  rcases h.toLab.compare v (Signal.saved xc xb.pending) mc mb (stack,1) [Back.back F,Back.back F]
      with ⟨w,n,run,pay⟩|⟨q,n,run,pay⟩
  · obtain ⟨r'',last,rd⟩ := h.toLab.rewind pay.ready (stack,1) []
    have paid := (base.chain run h.port.laws).chain last h.port.laws
    have m : Motion J box w₀ (w.change r'') i :=
      ((Motion.change w₀ r').chain (pay.motion i)).chain (Motion.change w r'')
    have b' := m.next.link hb
    have c' := (m.next.link hc).trans pay.tied
    have z : w.map.Agrees (g.tag j) a := (ac.own.later m.next).as
      ((by rw [(e.identified x).2] : w.map.key (key f₀) = w.map.key (g.tag i)).trans
        (c'.trans b'.symm))
    refine .inl ⟨w.change r'',_,h.emit paid,rd,m,z,?_⟩
    intro o T f d _ p
    have f' := m.next.trans f
    obtain ⟨u',a'⟩ := pay.paid o T f d.bank d.safe
      (White.alias p.1 (f.link b')) (xc.defer f' d.safe.1) (xb.defer f' d.safe.1)
      (fun k => (k xc.live).elim)
    refine ⟨u',?_⟩
    have y' := (m.retain _ y).1
    have z' : extraAt J box ((w₀.change r).change r') (anchor w₀.row i) (anchor w₀.row j) = 0 :=
      spent_pair xc xb
    rw [z',purse_change,purse_change] at a'
    have h' := outstanding_mono (J:=J) (T:=T) m.retain
    rw [escrow_change,escrow,escrow,no_payback (Or.inr y')]
    dsimp only [Point.change] at h' ⊢
    have l := scale_fee J i
    simp only [dispatchCost,add_mul,one_mul];omega
  have s := h.early base run
  have z := s.lift (W:=L) (c:=a) (d:=g.val j)
    fun _ v => (ac.next pay.next).restore (Hit.swap ((ab.next pay.next).restore (Hit.swap v)))
  refine .inr ⟨q,_,z,pay.next,?_⟩
  intro o T k f d _ _ l _ _ p
  have f' := pay.next.trans f
  have a' : M.prize T k c b := Award.swap ((ab.next pay.next).prize (M:=M)
    (Award.swap ((ac.next pay.next).prize (M:=M) p)))
  have t := pay.price o T f d.bank d.safe (xc.defer f' d.safe.1) (xb.defer f' d.safe.1)
    (Award.smaller a' l)
  have z' : extraAt J box ((w₀.change r).change r') (anchor w₀.row i) (anchor w₀.row j) = 0 :=
    spent_pair xc xb
  rw [z',purse_change,purse_change] at t
  simp only [add_mul,one_mul,escrow,dispatchCost];omega

end Issued
end Pass
end NR15.WP
