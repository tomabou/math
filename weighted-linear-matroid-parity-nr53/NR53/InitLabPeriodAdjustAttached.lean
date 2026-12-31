import NR53.InitLabPeriodAdjustData
import NR53.InitLabPeriodStrideWatch

/-! The saved address table sends the surcharge to exactly one active singleton. Other axes keep their old prices. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Matrix Finset Module Skew Skew.Hubs Front Phys Wedge Wedge.Recover Wedge.Spin
open Spin.Deferred Spin.Deferred.Ledger UpperFile
open Ordinary Recovery.Extract Substitute.Pool Rack NR53.Interval
open scoped Classical
variable {F G U : Type} [Field F] [DecidableEq F] {n m d h k rank H N w : ℕ} {δ : ℝ}
  {root : Fin n → Fin n} {V₀ : Type} [Fintype V₀] [DecidableEq V₀]
  {A : Mat F d m} {cost : Fin m → ℤ} {J : Selection m} {L : Prices d h}
  {g : Fin n → Prop} {q : Fin n → Fin n}
  {ρ : Fin n → ℕ} {prior : Cabinet F}
  {n₀ κ : ℕ} {o : Ledger.Atlas F V₀ n₀ d m}
  [Fintype U] [Fintype G] {D : Family F (Fin n) U} {R : Hubs D G}
open Phys.Reader Restitch Restart

section
variable {l : Answer} {opt : ℕ × ℕ × Bool} {b : Addr} {s : Slim.Start F} {c : Stock F}
  {z : Depot F} {board : Tableau F} {span tick t : ℕ} {f : Mem ℕ}
  {τ : Reprice.Task (Ordinary.Name m (chosen d l.2)) n}
  {e : ↥(chosen d l.2) → Fin n} {pieces : G → FamilyOut F (Fin n)}
  {L' : Prices d h} {J₁ : Selection m} {ι : Fin n ↪ Fin n₀}
  {i : Fin n} {y : Cabinet F}
namespace Bound

theorem adjusted_price {live : Mem Bool} {addr : Mem ℕ} (f : Mem ℕ)
    (size : z.1.1.1.1.1 = n) (i : Fin n) :
    (adjustDepot z d live addr f).1.1.2 i.val =
      z.1.1.2 i.val + 2*(adds n d live addr f i.val:ℤ) := by
  simp only [adjustDepot,Ordinary.raised,size,tab_in _ _ i.isLt]

theorem adjusted_off (a : Stock.Entrance R y g q d l e b.2.2 opt) (f : Mem ℕ)
    (size : z.1.1.1.1.1 = n) (i : Fin n) (h : ∀ j, e j ≠ i) :
    (adjustDepot z d l.2 b.2.2 f).1.1.2 i.val = z.1.1.2 i.val := by
  have u : adds n d l.2 b.2.2 f i.val = 0 := by
    rw [adds,tab_in _ _ i.isLt,totalN]
    apply sum_eq_zero
    intro j _
    split
    next a₁ =>
      obtain ⟨p,r⟩ := Bool.and_eq_true _ _ |>.mp a₁
      let k : ↥(chosen d l.2) := ⟨j,chosen_iff.mpr p⟩
      exact (h k (Fin.ext ((a.saved k).symm.trans (of_decide_eq_true r)))).elim
    · rfl
  rw [adjusted_price f size,u]
  simp

theorem adjusted_on (a : Stock.Entrance R y g q d l e b.2.2 opt) (f : Mem ℕ)
    (size : z.1.1.1.1.1 = n) (i : ↥(chosen d l.2)) :
    (adjustDepot z d l.2 b.2.2 f).1.1.2 (e i).val =
      z.1.1.2 (e i).val + 2*(f i.val.val:ℤ) := by
  rw [adjusted_price f size,adds,tab_in _ _ (e i).isLt,totalN,sum_eq_single i.val]
  · simp [a.saved i,chosen_iff.mp i.property]
  · intro j _ u
    split
    next a₁ =>
      obtain ⟨p,r⟩ := Bool.and_eq_true _ _ |>.mp a₁
      let k : ↥(chosen d l.2) := ⟨j,chosen_iff.mpr p⟩
      have d₀ : e k = e i := Fin.ext ((a.saved k).symm.trans (of_decide_eq_true r))
      exact (u (congrArg Subtype.val (a.gates d₀))).elim
    · rfl
  · simp

end Bound
end

/-! Increasing singleton coordinates preserves the matrix inequalities, parity and the full family of stored non-gate leaves. -/
section
variable {l : Answer} {opt : ℕ × ℕ × Bool} {b : Addr} {s : Slim.Start F} {c : Stock F}
  {z : Depot F} {board : Tableau F} {span tick t : ℕ} (f : Mem ℕ)
  {τ : Reprice.Task (Ordinary.Name m (chosen d l.2)) n}
  {e : ↥(chosen d l.2) → Fin n} {pieces : G → FamilyOut F (Fin n)}
  {L' : Prices d h} {J₁ : Selection m} {ι : Fin n ↪ Fin n₀}
  {i : Fin n} {y : Cabinet F}
namespace Bound
variable (v : Live (a₁:=l) τ (Branched.start z 0) c b root board opt rank H N t span tick ρ prior R g q e)
  (info : Guided (a₁:=l) τ (Branched.start z 0) c root R g q e)
  (gates : AllGates D g)

section

include v info in
theorem adjusted_realm (j : Fin n) (h : j ∈ Restart.realm τ) :
    (adjustDepot z d l.2 b.2.2 f).1.1.2 j.val = z.1.1.2 j.val := by
  obtain ⟨pieces,a⟩ := v.stage.image.branches
  apply adjusted_off v.stage.request f a.root.data.length
  intro i w
  rw [← w,info.units] at h
  exact unit_out τ i h

include v info gates in
set_option maxHeartbeats 700000 in
theorem adjusted_stack : ∃ parts, Settled R (Branched.start (adjustDepot z d l.2 b.2.2 f) 0) parts g q := by
  obtain ⟨pieces,a⟩ := v.stage.image.branches
  have size : z.1.1.1.1.1 = n := a.root.data.length
  have head : ∀ i, g i → R.hub (R.ofAxis i) = i := v.stage.request.display.head
  have one (i) (k : g i) : SingleGate R (R.ofAxis i) (q i) := by
    refine ⟨?_,?_,(v.stage.request.display.single i k).only⟩
    · rw [head _ k,gates.onGate _ k]
      exact one_ne_zero
    rw [head _ k]
    exact gates.silent _ k
  have quiet (i : Fin n) (k : g i) : (adjustDepot z d l.2 b.2.2 f).1.1.2 i.val = 0 := by
    rw [adjusted_off v.stage.request f size]
    · exact info.gates.quiet i ((info.dummies i).mp k)
    intro j w
    obtain ⟨l,u,h⟩ := (v.stage.request.cover i).mp ⟨j,w⟩
    have eq := head _ k
    rw [← h,(one _ u).mate.1,head _ u] at eq
    exact (one _ u).mate.2 (eq.symm.trans (head _ u).symm)
  have eq : ∀ i, ¬g (Wedge.home R i) →
      evalAt n (Branched.start z 0).1.1.1.2 i = evalAt n (Branched.start (adjustDepot z d l.2 b.2.2 f) 0).1.1.1.2 i := by
    intro i u
    apply (adjusted_off v.stage.request f size i ?_).symm
    intro j w
    obtain ⟨l,t,h⟩ := (v.stage.request.cover i).mp ⟨j,w⟩
    exact u (by rw [← h,Wedge.home,(one _ t).mate.1,head _ t]; exact t)
  have flat (i) (u : g (Wedge.home R i)) : (piles n (Branched.start z 0) i).1 = 0 :=
    old_flat v.stage _ (protected_of_home one i u)
  have same (i : Fin n) : tint ((adjustDepot z d l.2 b.2.2 f).1.1.2 i.val) = tint (z.1.1.2 i.val) :=
    tint_even _ (adjusted_price f size i)
  refine ⟨_,⟨⟨a.root.data,?_,?_,?_⟩,a.clean,replace_load a.saved eq flat⟩,
    replace_aux a.saved eq flat paint_odd gates head one,v.stage.request.tips,
    quiet,old_flat (y:=Branched.start z 0) v.stage,rfl⟩
  · change Front.Covers D (adjustDepot z d l.2 b.2.2 f).1.1.2
    intro i j u
    have p : 0 ≤ z.1.1.2 i.val + z.1.1.2 j.val := a.root.pair i j u
    rw [adjusted_price f size,adjusted_price f size]
    omega
  · intro i k
    change (0:ℤ) ≤ 0 + (adjustDepot z d l.2 b.2.2 f).1.1.2 i.val
    rw [quiet i (by by_contra h; exact k (gates.offGate _ h)),zero_add]
  intro i
  exact (same _).trans ((a.root.same i).trans (same _).symm)

end

/-! No changed singleton carries a marked cell. All stored time bounds and the current search request therefore remain valid. -/
section

include v in
set_option maxHeartbeats 520000 in
theorem adjusted_station : Stationed c b (ticket τ) span t H tick N ρ prior (Branched.start (adjustDepot z d l.2 b.2.2 f) 0) := by
  obtain ⟨pieces,a⟩ := v.stage.image.branches
  have size : z.1.1.1.1.1 = n := a.root.data.length
  let w := v.station
  refine ⟨w.labels,?_,w.clock.copy rfl rfl,w.order,w.sums,w.ids,
    w.prior.still (fun _ _ _ => rfl),w.clearance⟩
  apply Sheltered.retier w.partition w.order
  intro j L _ r
  refine r.copy (fun _ _ _ _ => rfl) ?_
  intro i _ p
  have k : (adjustDepot z d l.2 b.2.2 f).1.1.2 i.val = z.1.1.2 i.val := by
    apply adjusted_off v.stage.request f size
    intro j h
    obtain ⟨l,u,h⟩ := (v.stage.request.cover i).mp ⟨j,h⟩
    have t := old_flat v.stage i ⟨l,u,Or.inr h.symm⟩
    exact p.ne' (Nat.eq_zero_of_le_zero
      ((w.clock.time i).held.trans_eq ((w.clock.depth i).head.mp t)))
  change originalPrice _ _ ((adjustDepot z d l.2 b.2.2 f).1.1.2 i.val) _ = _
  rw [k]
  rfl

include v info gates in
set_option maxHeartbeats 750000 in
theorem Live.adjust :
    Live (a₁:=l) τ (Branched.start (adjustDepot z d l.2 b.2.2 f) 0) c b root board opt rank H N t span tick ρ prior R g q e := by
  obtain ⟨parts,a⟩ := adjusted_stack f v info gates
  obtain ⟨E,f₀,m₀,p⟩ := v.stage.image.matrix
  have w := on_board (y:=(Branched.start (adjustDepot z d l.2 b.2.2 f) 0)) a.stack.root.data m₀ v.stage.display.depth_valid v.pin
  exact v.restore a v.window (adjusted_station f v) v.resilient w p rfl rfl rfl

end

/-! Leg prices on the ordinary domain are fixed. The unit price realizes the prescribed subtraction. -/
section

include v info in
theorem adjusted_leaf (i : Fin n) (h₁ : i ∈ Restart.realm τ) :
    leafPrice n (c.strip (Branched.start (adjustDepot z d l.2 b.2.2 f) 0)) i = leafPrice n (c.strip (Branched.start z 0)) i := by
  change originalPrice _ _ ((adjustDepot z d l.2 b.2.2 f).1.1.2 i.val) _ = _
  rw [adjusted_realm f v info _ h₁]
  rfl

include v info in
set_option maxHeartbeats 500000 in
theorem adjusted_rates {fees : Fin n₀ → ℤ}
    (next : Guided (a₁:=l) τ (Branched.start (adjustDepot z d l.2 b.2.2 f) 0) c root R g q e)
    (plus : ∀ j : ↥(chosen d l.2), L'.price j.val = L.price j.val - (f j.val.val : ℤ))
    (rates : Rates (layout τ) J₁ cost L (effective ι c.virtual fees
      (leafPrice n (c.strip (Branched.start z 0))))) :
    Rates (layout τ) J₁ cost L' (effective ι c.virtual fees
      (leafPrice n (c.strip (Branched.start (adjustDepot z d l.2 b.2.2 f) 0)))) := by
  constructor
  · intro i
    rw [← rates.pair]
    simp only [effective,adjusted_leaf f v info _ (show (layout τ).leg (i,false) ∈
      Restart.realm τ from ⟨_,rfl⟩),adjusted_leaf f v info _ (show (layout τ).leg (i,true) ∈
      Restart.realm τ from ⟨_,rfl⟩)]
  intro j
  have away := Restart.unit_out τ j
  have plain : c.virtual (Units τ j).val ≠ true :=
    v.stage.image.outside _ (by rw [info.scope]; exact away)
  obtain ⟨parts,h₁⟩ := v.stage.image.branches
  have a := adjusted_on v.stage.request f (z:=z) h₁.root.data.length j
  rw [info.units] at a
  have k := rates.solo j
  change effective _ _ _ _ (Units τ j) = _ at k ⊢
  rw [effective,ite_eq_right plain,← info.gates.outer _ away] at k
  rw [effective,ite_eq_right plain,← next.gates.outer _ away,plus]
  change z.1.1.2 (Units τ j).val = _ at k
  change (adjustDepot z d l.2 b.2.2 f).1.1.2 (Units τ j).val = _
  omega

end

/-! All virtual clocks and displayed data stay synchronized with the same ledger entries. -/
section

include v info in
set_option maxHeartbeats 650000 in
theorem adjusted_watch {book : Ledger.Log F}
    (next : Guided (a₁:=l) τ (Branched.start (adjustDepot z d l.2 b.2.2 f) 0) c root R g q e)
    (u : Watched o A cost L J book κ l τ c (Branched.start z 0) root board R)
    (plus : ∀ j : ↥(chosen d l.2), L'.price j.val = L.price j.val - (f j.val.val : ℤ))
    (feas : Feasible A cost L' J (chosen d l.2)) :
    Watched o A cost L' J book κ l τ c (Branched.start (adjustDepot z d l.2 b.2.2 f) 0) root board R := by
  obtain ⟨e₀,D₀,J₀,C,f₀,vis,data,ref,legs,path,syn,rates,rep,w,enc⟩ := u.active
  refine ⟨feas,u.visible,u.paint,e₀,D₀,J₀,C,f₀,vis,data,ref,legs,path,?_,
    adjusted_rates f v info next plus rates,rep,w,enc⟩
  refine ⟨syn.valid,syn.reach,syn.cut,syn.pin,?_,syn.hue⟩
  intro j i k
  have i₀ : i ∈ Restart.realm τ := by
    rw [← info.scope]
    by_contra out
    exact v.stage.image.outside _ out ((syn.cut _).mpr ⟨j,k⟩)
  exact (adjusted_leaf f v info _ i₀).trans (syn.fee _ _ k)

end

/-! Transfer to the updated mathematical dual certificate and retain the whole physical input for the next step. -/
namespace Turn
variable {a : Turn F}
  {τ : Reprice.Task (Ordinary.Name m (chosen d a.params.2.2.1.2)) n}
  {e : ↥(chosen d a.params.2.2.1.2) → Fin n}

set_option maxHeartbeats 770000 in
theorem AttachedTo.adjust
    (u : a.AttachedTo o A cost L J κ τ root rank H N ρ prior g q e a.kit.depot a.kit.tick)
    (r : a.params.2.1 = d)
    (plus : ∀ i : ↥(chosen d a.params.2.2.1.2), L'.price i.val = L.price i.val - (f i.val.val : ℤ))
    (feas : Feasible A cost L' J (chosen d a.params.2.2.1.2)) :
    (a.adjust f).AttachedTo o A cost L' J κ τ root rank H N ρ prior g q e
      (a.adjust f).kit.depot a.kit.tick := by
  obtain ⟨U,G,fu,fg,D,R,w,v,info,gates⟩ := u
  have h₁ := Live.adjust f v info gates
  have h₂ := Guided.of_live h₁ info.dummies info.marker info.units info.named rfl gates
  have h₃ := adjusted_watch f v info h₂ w plus feas
  have eq : (a.adjust f).kit.depot =
      adjustDepot a.kit.depot d a.params.2.2.1.2 a.kit.addr.2.2 f := by rw [← r]; rfl
  rw [eq]
  exact ⟨U,G,fu,fg,D,R,h₃,h₁,h₂,gates⟩

end Turn

end Bound
end

end NR53.Branched.Rescan.Period
