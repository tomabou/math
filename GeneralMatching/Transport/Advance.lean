import GeneralMatching.Transport.Boot

/-! 動的問合せ、再配線、終了判定。反復の費用と報告数を同時に追跡する。 -/
namespace GM.Trans
open WM WM.Root WM.Engine WM.Machine WM.Machine.Code
open Flow (Changes)
open Stage (Impl Fees)
noncomputable section

/-- The two properties that will also be needed when the costs are changed.
The price and the comparison flow do not form part of the computed result. -/
structure Retained (G : Net) (d : Changes) (x : Scale.Vec Item) (l : ListE) : Prop where
  sub : l.Sublist G.edges
  keep : Fractional.Keeps (sys G d) x l.toFinset
  flat : ∃ p, ∀ e ∈ l, (sys G d).res p e = 0

variable {A σ : Type} {D : Size} {G : Net} {d : Changes} {f : Fees}
  {p : Impl A σ} {a : A} {R : Stage.Inv σ} {j r v l : ℕ}
  {S T : Root.State} {u : Cells} {s : Cable.Scene} {g : Save.Gains}
  {q : Oracle.Q} {y : Cable.Output} {z : Update D.h}
  {X : Scale.Vec Item} {opt : Scale.Biprice} {x : Memory σ D.h}

theorem order (e : Ready D G f p a R) (c : Fractional.Certificate (sys G d) D.M X opt)
    (run : Running D G d R j r x v) : j < D.budget ∧ r ≤ D.F.card*j := by
  obtain ⟨_,_,_,_,hc,_⟩ := run
  exact ⟨Fractional.iterations (setup e d) c hc.reach,hc.count (setup e d)⟩

theorem maintain (e : Ready D G f p a R) (old : D.good G S)
    (inv : GainInv G d D.n S g) {m : σ} (dyn : R (Root.image G.r S) g s m v)
    (acc : Account D G d j r T u) (desk : D.desk G T u s z.1)
    (edit : Delta.Valid (Root.image G.r S) (Root.image G.r T) z.2) (cnt : Delta.cost z.2 ≤ 2*l) :
    ∃ v', Running D G d R j r (Engine.replay p (D.cfg G.r) m z) v' ∧
      (Engine.P.replay D.h p).time (D.cfg G.r,m,z) + D.credit v' ≤
        D.credit v + D.replay f*l + 100*D.cost + 290 := by
  have new := valid (D:=D) (acc.reach.invariant (setup e d)).valid
  obtain ⟨_,_,spec⟩ := e.existsSpec
  have trace := spec.replay dyn edit (e.layout.allowed new) (e.layout.legal old new edit).legal []
  obtain ⟨s',v',hs,hy,ht⟩ := attach e.ports desk trace
  refine ⟨v',⟨T,u,s',_,acc,hy,inv.update e.layout old new edit,hs⟩,?_⟩
  have cost := Engine.P.replay_time p (D.cfg G.r) m z
  have credit := D.payment f v cnt
  omega

theorem advance (e : Ready D G f p a R)
    (acc : Account D G d j r S u) (desk : D.desk G S u s x.2)
    (inv : GainInv G d D.n S g) (dyn : R (Root.image G.r S) g s x.1 v)
    (ans : Reply G d D.K S q y.1) (dl : Cable.Delivers D.b D.w 0 D.h s (Root.image G.r S) q y)
    (pos : 0 < q.gamma) (t : ℕ) (ask : t+Cable.length y ≤ f.ask) :
    ∃ l v', Running D G d R (j+1) (r+l) (Engine.forward p (D.cfg G.r) x y) v' ∧
      t+(Engine.P.forward D.h p).time (D.cfg G.r,x,y)+D.credit v' + 300 ≤
        D.credit v + D.price f*l + D.query f := by
  have b := setup e d
  have old := valid (D:=D) (acc.reach.invariant b).valid
  obtain ⟨leg,pulse⟩ := ans.pulse dl e.layout.simple old.sub e.ports b.oneR pos D.M
  let wave := Root.choose D.K y
  let posted := Desk.send D.w D.b x.2 wave
  let edit := refit (D.cfg G.r) posted
  obtain ⟨H,reps,desk',ed,cnt,h₁⟩ := refit_spec e.layout e.ports old (desk.send leg)
  have acc' := acc.next b e.count ans.spec pos pulse reps
  obtain ⟨v',next,h₂⟩ := maintain e (z:=edit) old inv dyn acc' desk' ed cnt
  refine ⟨H.card,v',next,?_⟩
  have h₃ := Desk.P.send_time desk.length leg
  have h₄ := Engine.P.forward_time p (D.cfg G.r) x y
  have pay : t+Forest.bill D.w D.b D.h*wave.2.length ≤ D.cost*f.ask := by
    have h := D.credit_le (k:=0)
      (show t+wave.2.length+0 ≤ f.ask from (Nat.add_le_add_left (choose_length D.K y) t).trans ask)
    simpa only [Size.credit,mul_zero,add_zero] using h
  simp only [edit,posted,wave,Size.cfg,Size.query,Size.price,add_mul,mul_add,mul_one] at h₁ h₂ h₃ h₄ pay ⊢
  omega

theorem one (e : Ready D G f p a R) (c : Fractional.Certificate (sys G d) D.M X opt)
    (run : Running D G d R j r x v) :
    let cfg := D.cfg G.r
    let t := (Engine.P.step D.h p).time ((cfg,G.edges),x)
    (∃ l, Engine.step p cfg G.edges x=.inr l ∧ Retained G d X l ∧ t ≤ D.finish + D.query f) ∨
    (∃ y k u, Engine.step p cfg G.edges x=.inl y ∧ Running D G d R (j+1) (r+k) y u ∧
      t + D.credit u ≤ D.credit v + D.price f*k+D.query f) := by
  obtain ⟨S,u,s,g,acc,desk,inv,dyn⟩ := run
  have b := setup e d
  have saved := (Fractional.invariant b c acc.reach).1
  have good := valid (D:=D) (acc.reach.invariant b).valid
  obtain ⟨_,hk,spec⟩ := e.existsSpec
  have ask := spec.ask dyn (inv.asked e.layout.simple good.sub c saved)
  obtain ⟨q,hq,dl⟩ := ask.reply
  have ans := inv.answer e.layout good hk hq
  have spent := ask.spent
  dsimp only
  by_cases stop : (p.ask.fn x.1).1.1 ≤ 0
  · have zero := le_antisymm (ans.val.symm.trans_le stop) ans.nn
    refine .inl ⟨Desk.solution D.w G.r x.2.2 G.edges,by rw [Engine.step,if_pos (decide_eq_true stop)]; rfl,?_,?_⟩
    · refine ⟨List.filter_sublist,by rw [desk.solution]; exact saved, (view q).p,?_⟩
      intro i hi
      exact ans.spec.price.zero (good.pos b.pos) zero i
        (by rw [← desk.solution]; exact List.mem_toFinset.mpr hi)
    · have done := Engine.P.exit_time p (D.cfg G.r) G.edges x stop
      have scan := (Desk.P.solution_time D.w G.r x.2.2 G.edges).trans
        (Nat.add_le_add_right (Nat.mul_le_mul_left _ e.edges) 15)
      have pay := Nat.mul_le_mul_right f.ask D.cost_ge
      simp only [Size.cfg,Size.finish,Size.query,one_mul,add_mul] at done scan pay ⊢
      omega
  · have pos := (lt_of_not_ge stop).trans_eq ans.val
    obtain ⟨k,u,next,charge⟩ := advance e acc desk inv dyn ans dl pos _ spent
    refine .inr ⟨_,k,u,by simp only [Engine.step,decide_eq_true_eq,if_neg stop],next,?_⟩
    have go := Engine.P.next_time p (D.cfg G.r) G.edges x stop
    omega

end
end GM.Trans
