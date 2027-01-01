import FastLDMI.Global.Marked.Termination

/-! # The three complete-table calls on their exact runtime state -/

open Matrix Finset LDMI LDMI.Check Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Marked
open Numeric Numeric.Dynamic Polar Arbor Scaling
noncomputable section

variable {T I K W : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I] [Field K]
    {A A' : Mat (Axes T I) K} {α : I → ℤ} {B : Numeric.Tree T W}
    {y y' : Numeric.Face T I K} {F Q : Chart T I K}
    {X Y Z : Store (Axes T I) K} {L J G : Square T I K}
    {D : Distance.MatrixD (Axes T I) W}
    {N M u R τ fee g n : ℕ} {data : Data T I} {q : Cap}
    {t : Finset T} {d : Finset I}

open Doubling

variable [DecidableEq K] {c₀ : Controller (Fin n) I K} {x₀ x₁ x₂ : Packet (Fin n) I K}
  {data₀ : Data (Fin n) I} {τ₁ : ℕ} {C : Cargo (Fin n) I K} {k j l p z : ℕ}
  {A₀ : Mat (Axes (Fin n) I) K} {B₀ : Numeric.Tree (Fin n) W}
  {D₀ : Distance.MatrixD (Axes (Fin n) I) W}
  {y₀ : Numeric.Face (Fin n) I K}
  {X₀ : Store (Axes (Fin n) I) K} {L₀ : Square (Fin n) I K}

theorem Budget.batch (h : Budget c₀ data₀ N R τ τ₁ fee)
    (v : Numeric.Valid A₀ α B₀ y₀) (a : Base B₀ D₀ y₀ X₀)
    (m : FullTable y₀ X₀ L₀) (b : Bounded data₀.M R X₀)
    (cache : c₀.side.resident y₀.chart X₀ C)
    (seen : Chart.Seen y₀.marks y₀.origin) (strict : ∀ e, y₀.chart.tight ∅ e → e = ∅) :
    ∃ p t y' r, batchOp c₀ α data₀ (packet y₀ X₀ L₀ C) p t ∧
      Numeric.Face.Marked data₀ y₀ start y' r ∧ High.Output data₀.M B₀ D₀ X₀ y' p.band ∧
      c₀.side.resident y'.chart p.1.snap.tree p.2.2 ∧
      t + funds c₀.side data₀.M R (τ+τ₁) p.1.snap.tree p.2.2 ≤
        funds c₀.side data₀.M R (τ+τ₁) X₀ C +
        price fee*Dispatch.upper data₀.M r := by
  obtain ⟨L,f,e⟩ := m
  change L₀ = table y₀.chart L at e
  subst L₀
  have o := Ready.intro v a b f
  obtain ⟨y',Y,J,C',p,r,w,u,t,h₀,c',q₀,cost⟩ := h.loop o cache seen strict (q:=start) (Nat.pow_pos data₀.large)
  exact ⟨_,_,_,_,⟨_,w,rfl⟩,u,t.output q₀ h₀,c',
    Doubling.wrapper data₀.large (Nat.mul_pos (by decide : 0 < 6) h.pos) cost⟩

def initial (c : Controller T I K) (X : Store (Axes T I) K) (A : Mat (Axes T I) K) := do
  let b ← Pulse.le c.pairs.len 0
  Pulse.test b (fun _ => c.side.install X A) (fun _ => Pulse.ref none)

def boot (c : Controller T I K) (r : Cache.Raw T I K) := do
  let X ← Pulse.fst r
  let A ← Pulse.snd r
  let G ← Cache.execute c.axes c.kernel r
  let C ← initial c X A
  Pulse.join G C

def init (c : Controller T I K) :
    Task (Cache.Raw T I K) (Square T I K × Cargo T I K) :=
  fun x z t => z = (boot c x).val ∧ t = (boot c x).time

theorem init_det (c : Controller T I K) : Task.Deterministic (init c) :=
  fun a b => ⟨a.1.trans b.1.symm,a.2.trans b.2.symm⟩

theorem init_run {c : Controller T I K}
    (x : Cache.task c.axes c.kernel (X,A) G g) :
    let p := initial c X A
    init c (X,A) (G,p.val) (12+g+p.time) := by
  constructor
  · rw [x.1]; rfl
  rw [x.2]
  change _ = 2+1+(2+1+(_+1+((initial c X A).time+1+4)))
  omega

def high (c : Controller (Fin n) I K) (data : Data (Fin n) I) : Rack (Fin n) I K :=
  ⟨init c,watchOp c,fun α => batchOp c α data,c.side.update,c.side.ready data.M,c.side.balance⟩

theorem raised_bound (p : 0 < M) (h : Bounded M R X)
    (s : Global.Shift M X Y 2) : Bounded M (R+2) Y := by
  intro i hi
  have w := s i hi i hi
  rw [Meter.top_height M Y hi,Meter.top_height M X hi] at w
  rw [Nat.add_mul]
  have a := h i hi
  change Meter.above M univ Y i ≤ Meter.above M univ X i + 2 at w
  omega

theorem begin_cache {c : Controller T I K} {a : ℕ}
    (s : Side.Valid c.side c.positive data N R τ₁ a)
    (v : Prepared data.M R y.chart X L) (q : Fresh y) (h : 0 < N) :
    let w := initial c X y.chart.mat
    c.side.ready data.M y X w.val ∧ w.time + c.side.balance w.val ≤ 6+(a*N) + 1 := by
  by_cases z : c.pairs.len ≤ 0
  · have j : IsEmpty I := Fintype.card_eq_zero_iff.mp
      (by rw [← c.pairs.length_eq];omega)
    have t : Strict y := fun e _ => eq_empty_of_forall_notMem fun i _ => isEmptyElim i
    have y₀ := s.install v t
    simp only [initial,Pulse.bind_val,Pulse.bind_time,Pulse.le,Pulse.test,
      decide_eq_true z,if_true]
    exact ⟨.inr ⟨t,fun _ => y₀.1⟩,by have := y₀.2;omega⟩
  have j : Nonempty I := Fintype.card_pos_iff.mp
    (by rw [← c.pairs.length_eq];omega)
  simp only [initial,Pulse.bind_val,Pulse.bind_time,Pulse.le,Pulse.test,
    decide_eq_false z,Bool.false_eq_true,if_false,Pulse.ref_val,Pulse.ref_time,s.zero]
  exact ⟨.inl ⟨j,q,rfl⟩,by omega⟩

theorem Budget.serves (h : Budget c₀ data₀ N R τ τ₁ fee)
    {ε S U β γ : ℝ} (z : MM.Realizes c₀.kernel ε S U β γ)
    (s : Tier.Service.Size c₀.axes.len N data₀.M u)
    (rate : Cache.rate β γ ε N*N*data₀.M ≤ fee) :
    Rack.Serves (high c₀ data₀) W data₀ N R (τ+τ₁) (price fee) := by
  have a : 4*fee ≤ price fee := by unfold price; omega
  obtain ⟨j,e,side⟩ := h.search
  refine ⟨init_det _,watchDet c₀,batch_det h.deterministic,?_,?_,?_,?_⟩
  · intro A α B D y X v _ r b _ fresh
    obtain ⟨G,⟨t,g,bill⟩,u⟩ := Cache.build s z v.origin.1 r.ordinary
    obtain ⟨L,w,eq⟩ := u
    have install := begin_cache (c:=c₀) side (Ready.intro v r b w).prepared fresh h.positive
    refine ⟨G,_,_,init_run g,?_,⟨L,w,eq⟩,install.1⟩
    have a₀ := bill.trans (Nat.mul_le_mul_right _ rate)
    have a₁ := install.2
    change 12+t+_+c₀.side.balance _ ≤ _
    have := Nat.mul_le_mul_right N e
    have := Nat.mul_pos h.pos h.positive
    rw [price,Nat.mul_assoc,Nat.mul_assoc]
    omega
  · intro A α B D y X G C v _ r f _ b large fresh
    obtain ⟨p,j,l,o,reg,t⟩ := h.watch v r f b large fresh C
    exact ⟨p,j,l,⟨o,.inr ⟨o.strict,fun _ => reg⟩⟩,t.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ a) _)⟩
  · intro A α B D y X G C v _ r f c b large seen strict
    rcases c with ⟨⟨i⟩,a,_⟩ | ⟨_,ready⟩
    · have := (a i).symm.trans (seen i)
      contradiction
    obtain ⟨p,t,y',r',g,u,w,r₁,z₀⟩ := h.batch v r f b (ready large) seen strict
    exact ⟨p,t,y',r',g,u,⟨w,.inr ⟨w.strict,fun _ => r₁⟩⟩,z₀⟩
  intro A α B B' D E y X Y G J C δ v r f v' r' f' c b shift loss
  obtain ⟨L,w,_⟩ := f
  obtain ⟨H,w',_⟩ := f'
  rcases c with ⟨j,fresh,rfl⟩ | ⟨strict,ready⟩
  · have b := side.idle y.chart.live Y
    change (high c₀ data₀).ready _ Y (c₀.side.update y.chart.live Y none).val ∧ _
    refine ⟨.inl ⟨j,fresh,b.1⟩,?_⟩
    change _ + c₀.side.balance (c₀.side.update y.chart.live Y none).val ≤ c₀.side.balance none + _
    rw [b.1]
    exact (Nat.add_le_add_right (b.2.trans (Nat.mul_le_mul_right _ (e.trans (by omega)))) _).trans_eq (Nat.add_comm ..)
  have strict' := Covered.strict_raise strict δ
  have y₀ := side.update (F:=y.chart) (Q:=(y.raise δ).chart) (C:=C)
    rfl strict strict' (fun large => ⟨(Ready.intro v r (b large) w).prepared,
      (Ready.intro v' r' (raised_bound data₀.large (b large) shift) w').prepared,ready large⟩) loss
  exact ⟨.inr ⟨strict',y₀.1⟩,y₀.2.trans (Nat.add_le_add_left
    (Nat.mul_le_mul_right _ (e.trans (by omega))) _)⟩

end
end FastLDMI.Global.Marked
