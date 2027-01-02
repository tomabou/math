import NR53.SilentEditPull
import NR53.SilentSendProgram
import NR53.LadderPublish
import NR53.ReserveTell
import NR53.LadderSubmit

/-! Every legal ascent terminates by the mathematical remaining-work measure. The cached raw ray remains covered up the whole chain. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.Look
open Finset Reserve Alarm
variable {F X Y Z : Type} [Field F] [DecidableEq F] {n m i j : ℕ}
open Skew Skew.Hubs Wedge
variable {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {x : Cabinet F} {P : H → FamilyOut F (Fin n)}
variable (w : Look R x P) {ρ : Fin n → ℕ} {z : Carried F} {base : Mem ℕ}
  {ds : List Alarm.Record} {d : Alarm.Record}
open Stages Phys Phys.Bands Activity Pilot
open Scope
variable {r : ℕ} {v : Held.Frame F}
variable {v' : Held.Frame F} {s : Pocket F} {i₀ k t : ℕ} {e : Engine F}
variable {a : Film F}
variable {c : Device F} {s' : Pocket F} {z' : Carried F}
open EchoCheck Skew.Hubs.Delayed

section
variable {q : Reel F} {π : Plan} (y : Look w.peel.hubs (hopBack x) w.peel.parts)
open Classical
variable {ρ' : Fin n → ℕ} {A : Posted F (Fin n)} {l : ℕ}
variable {u v₀ : Delayed.Desk F w.peel.Tops (Fin n)}
  {Z₀ : Fin n → Finset w.peel.Free} {i₁ : Fin n} {b : ℕ}
variable {β : ℕ} {s₁ : Reserve.Station F} {Q : Reserve.Index} {j₁ : Fin n}
open Matrix Wedge.Ladder
variable {L : Set (Fin n)} {V : w.afterHubs.Resolution} {N : ℕ}
  {f : Cursor F} {Y : Mem Bool}
open Skew.Hubs.EndTime
variable {old pins names : Mem ℕ} {k₁ : Fin n}
variable {B T : ℕ} {p₀ p₁ : Mem ℕ} {u₀ u₁ : Delayed.Desk F w.peel.Tops (Fin n)}
variable {i₂ : Fin n} {v₁ v₂ : Delayed.Desk F w.peel.Tops (Fin n)}
  {k₂ r₂ t₂ : ℕ}
open OrderTree
variable {J α ω : ℕ} {S T₁ : Finset ℕ} {G G' : OrderTree.Log.Book} {σ : Fin n → Bool}
variable {C : Mem (ℕ × F)} {a₀ : Front.Data F} {m₀ : Stick F}
open Reserve.Splice
variable {extras : Mem ℕ} {M : Table F w.peel.Tops (Fin n)}
variable {tips : Mem ℕ} {g₀ : w.peel.Tops} {s₀ : Strip F}
variable {d₀ : Reserve.Dir} {j₀ : ℕ} {hd₀ : Reserve.Header}
variable {A' : Posted F (Fin n)} {M' : Table F w.peel.Tops (Fin n)}
  {raw : Reserve.Header} {d₁ : Reserve.Dir}
variable {p : Tablet F}
variable {pool : Keys} {z₀ : Fin n → F} {link : Union.Links} {targets : Fin n → Prop}
variable {ids : Ids}
variable {pane : Reserve.Pane F} {bit : Bool}
variable {p' : Tablet F} {ds₀ ds₁ : Ids}

theorem climb_to_stop (a : InputOK w.afterHubs a₀)
    {u : Delayed.Desk F w.peel.Tops (Fin n)} {p : Tablet F}
    (h : w.Houses ρ N B names u S k p) (g : Delayed.Good V L w.fixedOld u)
    (l : i₁ ∈ L) (e : w.afterHubs.permits u.M i₁) (c : ¬u.L.used i₁)
    (b : Reserve.Covers w.afterData Q u.L i₁ (Skew.axis F i₁)) :
    ∃ v p' t, Delayed.Chain w.afterHubs L w.fixedOld u v t ∧ Stairs a₀ Q k i₁.val p t p' ∧
      w.Houses ρ N B names v S k p' ∧ v.L = u.L ∧ w.afterHubs.permits v.M i₁ ∧
      ¬v.L.used i₁ ∧ ¬Pressure w.afterData w.afterHubs v.M v.L v.order i₁ ∧
      (∀ g, (v.M g).live ↔ (u.M g).live) := by
  have m := w.as_office g.frame h a
  by_cases z : Pressure w.afterData w.afterHubs u.M u.L u.order i₁
  · obtain ⟨j,r,y,w₀⟩ := w.house_climb h a g.frame e z
    have v : Delayed.Move w.afterHubs L w.fixedOld u (u.pullAt w.afterHubs i₁ j) :=
      .rise l e c z r y
    obtain ⟨q,s,t,f,d,o,u₀,x,y₀,z₀,a₁⟩ :=
      climb_to_stop a w₀ (g.follow v) l (g.permits v _ e) c b
    refine ⟨q,s,t+1,?_,.more ((m.check_ok b).mpr z) (w.view_raise h a g.frame e z) d,
      o,u₀,x,y₀,z₀,fun k => (a₁ k).trans ((g.frame.pull_fuse e z r y).live k)⟩
    rw [Nat.add_comm]
    exact (Delayed.Chain.step .nil v).trans f
  exact ⟨u,p,0,.nil,.stop (Bool.eq_false_iff.mpr (mt (m.check_ok b).mp z)),
    h,rfl,e,c,z,fun _ => Iff.rfl⟩
termination_by Delayed.due w.afterHubs u
decreasing_by exact g.drop v

end

/-! The stage invariant yields raw and corrected coverage for the very same ascent. Reuse the certified notification list by determinism. -/
section
variable {q : Reel F} {π₀ : Alarm.Plan} (y : Look w.peel.hubs (hopBack x) w.peel.parts)
open Classical
variable {ρ' : Fin n → ℕ} {A : Posted F (Fin n)} {l : ℕ}
variable {u v₀ : Delayed.Desk F w.peel.Tops (Fin n)}
  {Z₀ : Fin n → Finset w.peel.Free} {i₁ : Fin n} {b : ℕ}
variable {β : ℕ} {s₁ : Reserve.Station F} {Q : Reserve.Index} {j₁ : Fin n}
open Matrix Wedge.Ladder
variable {L : Set (Fin n)} {V : w.afterHubs.Resolution} {N : ℕ}
  {f : Cursor F} {Y : Mem Bool}
open Skew.Hubs.EndTime
variable {old pins names : Mem ℕ} {k₁ : Fin n}
variable {B T : ℕ} {p₀ p₁ : Mem ℕ} {u₀ u₁ : Delayed.Desk F w.peel.Tops (Fin n)}
variable {i₂ : Fin n} {v₁ v₂ : Delayed.Desk F w.peel.Tops (Fin n)}
  {k₂ r₂ t₂ : ℕ}
open OrderTree
variable {J α ω : ℕ} {S T₁ : Finset ℕ} {G G' : OrderTree.Log.Book} {σ : Fin n → Bool}
variable {C : Mem (ℕ × F)} {a₀ : Front.Data F} {m₀ : Stick F}
open Reserve.Splice
variable {extras : Mem ℕ} {M : Table F w.peel.Tops (Fin n)}
variable {tips : Mem ℕ} {g₀ : w.peel.Tops} {s₀ : Strip F}
variable {d₀ : Reserve.Dir} {j₀ : ℕ} {hd₀ : Reserve.Header}
variable {A' : Posted F (Fin n)} {M' : Table F w.peel.Tops (Fin n)}
  {raw : Reserve.Header} {d₁ : Reserve.Dir}
variable {p : Tablet F}
variable {pool : Keys} {z₀ : Fin n → F} {link : Union.Links} {targets : Fin n → Prop}
variable {ids : Ids}
variable {pane : Reserve.Pane F} {bit : Bool}
variable {p' : Tablet F} {ds₀ ds₁ : Ids}
variable {b₁ : ℕ} {o : Office F} {Q' : Reserve.Index}

theorem send_ready (e : Output π₀ x d) (h₀ : More (Reserve.seed x.1.1.1.1.1.2 d) Q β)
    (g₀ : Delayed.Chain w.afterHubs Set.univ w.fixedOld (Delayed.Desk.init w.afterHubs) u b)
    (d₀ : w.ReadyBook Q u.L) (y₀ : w.ReadyAt Q i₁)
    (h : w.Houses ρ N B names u S k p) (a : InputOK w.afterHubs a₀)
    (g₁ : Delayed.Good V L w.fixedOld u) (l : i₁ ∈ L)
    (q : w.afterHubs.permits u.M i₁) (c : ¬u.L.used i₁)
    (r : i₁ ∉ w.unpassed ρ B) (m : p.1.1.2.1.2 < OrderTree.limit p.1.1.1)
    (ids : Ids) :
    ∃ v p' T z t ids',
      Delayed.Chain w.afterHubs L w.fixedOld u v (t+1) ∧
      Reserve.Broadcast Q k i₁.val (asOffice a₀ p) z t ids ids' ∧
      Reserve.Released w.afterHubs u.M v.M ids ids' ∧
      Implements w.afterHubs z k v ∧ w.ReadyBook Q v.L ∧
      (∀ j, v.L.used j ↔ j = i₁ ∨ u.L.used j) ∧
      (∀ k, (v.M k).live ↔ (u.M k).live) ∧
      Transmission a₀ p Q k i₁.val (w.dye i₁) ids t p' ids' ∧
      w.Houses ρ N B names v T k p' ∧
      Log.placeCost (insertion p i₁.val (w.dye i₁)) + prepay p.1.1.1 T ≤
        2*perInsert p.1.1.1 + prepay p.1.1.1 S := by
  have raw₀ := w.registered_raw e h₀ g₀ d₀ y₀
  have ofc := w.as_office g₁.frame h a
  obtain ⟨v,p',t,path,run,h',v₀',q',c',z',stay⟩ := w.climb_to_stop a h g₁ l q c raw₀
  have g := path.good g₁
  have cover : ∀ v', Delayed.Chain w.afterHubs L w.fixedOld u v' t → v'.L = u.L →
      Reserve.Covers w.afterData Q v'.L i₁ (w.afterHubs.ray v'.M i₁) := by
    intro v' y f
    exact w.registered_trial e h₀ (g₀.trans (y.mono (Set.subset_univ _))) (by rwa [f]) y₀
  have m' : p'.1.1.2.1.2 < OrderTree.limit p'.1.1.1 := by rw [run.fixed.1];exact m
  obtain ⟨j,T,o,l₀,u',y⟩ := w.house_commit h' a g.frame q' z' c' g.fresh
    (cover _ path v₀') r m'
  have f := ofc.limit g₁ path
  obtain ⟨out,send,bits⟩ := ofc.tell l₀ g₁ l q c raw₀
    ⟨⟨_,run.ascent,rfl⟩,f⟩ cover ids
  refine ⟨_,_,T,_,t,out,path.step (.issue l q' c' z' o),send,bits,l₀,?_,?_,?_,
    Reserve.Splice.combine run send _,u',?_⟩
  · rintro j (rfl|z)
    · exact y₀
    · exact d₀ _ (v₀' ▸ z)
  · intro i
    change i = i₁ ∨ v.L.used i ↔ _
    rw [v₀']
  · intro i
    refine Iff.trans ?_ (stay i)
    simp only [Delayed.Desk.addAt,Delayed.finish]
    split
    next t₀ => exact (g.frame.finish_fuse q' z' c' g.fresh o t₀).live i
    exact Iff.rfl
  · unfold insertion at y ⊢
    rw [run.fixed.1] at y
    exact y

/-! Admission, publication and notification from one climb. The table after this transition carries the same degree ledger as the proof office. -/
section
variable {pₐ : Reserve.Policy F} {a₁ a₂ : Agenda} {zₐ z_b : Reserve.Queue F}
  {b' r₀ : ℕ}

theorem send_submit (e : Output π₀ x d)
    (h : w.Houses ρ N B names u S k p) (a : InputOK w.afterHubs a₀)
    (m₀ : w.Buffer d k u (asOffice a₀ p,Q) b)
    (g₀ : Delayed.Good V L w.fixedOld u) (l : i₁ ∈ L)
    (q : w.afterHubs.permits u.M i₁) (c : ¬u.L.used i₁)
    (r : i₁ ∉ w.unpassed ρ B) (m : p.1.1.2.1.2 < OrderTree.limit p.1.1.1)
    (ids : Ids) :
    ∃ v p' T o Q' t ids',
      w.Update d k L u v (asOffice a₀ p,Q) (o,Q') b (b+(t+1)) (true,i₁.val,0)
        (receipt (setup x n k) (o,Q') i₁.val t) ∧
      Replied (setup x n k) (asOffice a₀ p,Q) i₁.val ids (o,Q') ids' t ∧
      Reserve.Released w.afterHubs u.M v.M ids ids' ∧
      (∀ j, v.L.used j ↔ j = i₁ ∨ u.L.used j) ∧
      (∀ k, (v.M k).live ↔ (u.M k).live) ∧
      Transmission a₀ p Q' k i₁.val (w.dye i₁) ids t p' ids' ∧
      w.Houses ρ N B names v T k p' ∧
      Log.placeCost (insertion p i₁.val (w.dye i₁)) + prepay p.1.1.1 T ≤
        2*perInsert p.1.1.1 + prepay p.1.1.1 S := by
  let c₀ := setup x n k
  let q' := allowEntry c₀ Q i₁.val
  have z := admit_more c₀ Q i₁.val
  have r₁ : Reserve.Good Q := m₀.lists.good ((seed_more ..).good good_base)
  have h₁ := m₀.lists.trans z
  obtain ⟨v,p',T,o,t,out,path,send,bits,yes,d',u',same,transmit,h',cost⟩ :=
    w.send_ready e h₁ m₀.reached (w.registered_more z r₁ m₀.ready)
      (w.admitted i₁ k r₁) h a g₀ l q c r m ids
  have s : Reserve.Submit c₀ (asOffice a₀ p,Q) i₁.val (o,q') t := ⟨rfl,send.base⟩
  refine ⟨v,p',T,o,q',t,out,⟨⟨t+1,Nat.succ_pos _,rfl,path⟩,.send s,
    ⟨m₀.reached.trans (path.mono (Set.subset_univ _)),yes,d',?_⟩,s.credit c u'⟩,
    ⟨rfl,send⟩,bits,u',same,transmit,h',cost⟩
  rw [cost_insert c u',mul_add]
  exact h₁

end

end

end NR53.Front.Look
