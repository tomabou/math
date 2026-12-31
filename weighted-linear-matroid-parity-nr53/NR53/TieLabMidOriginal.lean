import NR53.TieLabMidPages

/-! Target and transition data produced at the start of the ascent. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Middle
open Matrix Finset Skew Skew.Hubs Front Wedge Phys Classical
open Wedge.Spin Phys.Reader Phys.Reader.Collect.ByOwner Branched
open Ordinary Phase NR53.Repair.Actual.Forest
variable {F : Type} [Field F] [DecidableEq F] {r p h n : ℕ}
  {A : Mat F r p} {J V : Selection p} {S : Selection r}
  {w : Fin p → ℤ} {L : Prices r h} {d : ℕ} {v : Addr} {l : Answer}
  {τ : Reprice.Task (Ordinary.Name p S) n} {a : Layout p S n}
  {C K G D : Matrix (Fin n) (Fin n) F}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)} {g : Fin n → Fin n}
  {z : Cabinet F} {x y : Tableau F} {κ κ' : Replace.Packet F}
  {H : Form F (Fin n → F)}
  {α β γ : Spin.Structure (Fin n)} {π P Q : Fin n → ℤ}
  {side : Fin n → Bool} {Y : FamilyOut F (Fin n)}
  {A₀ A₁ B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {heads labels : Mem ℕ} {i j : Fin n}
local notation "rc" => (Sum.inl : Fin p → Name p S)
open Postorder Postorder.Split Branched.Refill Branched.Rescan.Renew
open Phys.Reader.Collect.Balance
variable {old newer : Mem Bool} {cap : ℕ} {s : Raise.Batch F} {z' : Cabinet F}
  {C₀ : Matrix (Fin n) (Fin n) F}
open Contacts.Remap
variable {cuts : Postorder.Split.Table} {pos : Mem ℕ} {out : Raise.Done F}
  {ν : Reprice.Task (Ordinary.Name p S) n}
variable {file : Refill.File F} {pin : Fin n → Fin n}
  {G₀ : Fin n → FamilyOut F (Fin n)} {R : ℕ} {Z : Grid F}

def destination (ν : Reprice.Task (Ordinary.Name p S) n) (s : Raise.Batch F)
    (out : Raise.Done F) : Target F (Ordinary.Name p S) n :=
  ⟨s.rows,rowBits n s.rows,s.run.start n,readable n out.1,ν⟩

structure Refreshed [NeZero n] (τ ν : Reprice.Task (Ordinary.Name p S) n) (z : Cabinet F)
    (K : Matrix (Fin n) (Fin n) F) (M : (Fin n → F) →ₗ[F] (Fin n → F))
    (s : Raise.Batch F) (out : Raise.Done F)
    (G D : Matrix (Fin n) (Fin n) F) (labels : Mem ℕ) : Prop where
  place : ν.place = τ.place
  charged : Tolls ν (leafValues n out.1)
  short : Runs.Short.Sound (clip n s.rows out.1 out.2.1) out.2.2.1 out.2.2.2
  newBasis : Pulls D (Old.basis n out.2.1 out.2.1.1) (Gauge.relabel M G)
  option : ∀ (R : ℕ) (Z : Grid F),
    Corrected (destination ν s out) (currentPin n z) (evalAt n z.1.1.1.2) (piles n z) K D
      (discharge n s.rows labels out R Z)

/-! Obtain a fully corrected cut for every row table sent to the ascent. -/
set_option maxHeartbeats 1300000 in
theorem Linked.refresh [NeZero n] (y : Linked z K N out.1 β P A₁ G D out.2.1 H)
    (e : Branched.Aligned (Branched.layout τ) β)
    (u : Roots (Recording.label τ) (currentPin n z) (shade n z)
      (evalAt n z.1.1.1.2) (piles n z) K M)
    (t : Separate (Restart.realm τ) (currentPin n z) (piles n z))
    (a : ν.place = τ.place) (c : Tolls ν (leafValues n out.1))
    (lab : ∀ i, labels i.val = (Recording.label τ i).val)
    (d₀ : s.rows ≤ n) (b : Splice.Sound n out.2)
    (h : Flip.Encodes out.1.1 (readable n out.1) (rowBits n s.rows))
    (v : shade n z = rowBits n s.rows)
    (m : ∀ i : Fin n, |leafValues n out.1 i - s.run.start n i| + (spanAt out.2.1 i.val : ℤ)
      ≤ Repair.length (piles n z i)) :
    Refreshed τ ν z K N s out G D labels := by
  obtain ⟨γ,g⟩ := y.post e u t
  have x := g.tiled d₀ b h
  obtain ⟨_,k⟩ := y.kept
  have sh := y.shift.shade
  have gr := sh.cross (graded_off u.graded)
  rw [v] at sh gr

  have same : Recording.label ν = Recording.label τ := by
    funext i
    simp only [Recording.label,Reprice.Task.name,Reprice.Task.snd,a]
  refine ⟨a,c,x.short,?_,?_⟩
  · rw [Actual.Old.final_basis k.taped y.size];exact y.shift.pull
  intro R Z
  obtain ⟨l,raw,fee⟩ := x.level g same c lab (transport_alt _ u.alt) gr R Z
  refine ⟨rfl,d₀,discharge_shade ..,?_,sh,y.localD,y.shift.unit,
    ⟨_,l,y.chart.symm⟩,?_⟩
  · rw [fee];exact y.shift.keep
  intro i
  rw [raw,discharge_count]
  exact m i

/-! Use the same endpoint placement for the updated tolls and compare the new spans. -/
theorem toll_names (v : Recording.label ν = Recording.label τ) (b : Tolls ν π) :
    ∃ μ : Reprice.Task (Ordinary.Name p S) n, μ.place = τ.place ∧ Tolls μ π := by
  have e (i : Ordinary.Name p S) :
      π (τ.fst i) + π (τ.snd i) = ν.toll (ν.name (τ.fst i)) := by
    let j := ν.name (τ.fst i)
    have y : ν.snd j = τ.snd i := by
      change Recording.label ν (τ.fst i) = _
      rw [v,Recording.label,Reprice.Task.left]
    have z : τ.fst i = ν.fst j :=
      (ν.pairs _ (show ν.name (τ.fst i) = j from rfl)).resolve_right
        (fun a => τ.diff i (a.trans y))
    exact (congrArg₂ Int.add (congrArg π z) (congrArg π y.symm)).trans (b _)
  exact ⟨⟨τ.place,fun i => ν.toll (ν.name (τ.fst i)),fun _ => ν.even _,τ.viable⟩,rfl,e⟩

theorem Sliced.tint {op : Sparse.Diagonal F} {O : Form F (Fin n → F)}
    (e : Sliced τ z K M x s α Q B D)
    (v : Renewed s (Branched.layout τ) α β Q P B A₁ G C O out op) :
    readColors n out.1 = shade n z := by
  rw [← e.colors]
  funext i
  exact congrFun v.tint i.val

theorem Sliced.time_new {op : Sparse.Diagonal F} {O : Form F (Fin n → F)}
    (e : Sliced τ z K M x s α Q B D)
    (v : Renewed s (Branched.layout τ) α β Q P B A₁ G C O out op) (i : Fin n) :
    |leafValues n out.1 i - s.run.start n i| + (spanAt out.2.1 i.val : ℤ) ≤
      Repair.length (piles n z i) :=
  (v.span i).trans ((le_add_of_nonneg_left (abs_nonneg _)).trans (e.time i))

/-! Feed the actual local solver result and its paid postorder to the input of the ascent. -/
section
open Substitute.Pool Phys.Uncut Phys.Uncut.Timeline.Track
variable {c : Fin p → ℤ} {solver : Sparse.Input F → Sparse.Stage F}

structure Revised [NeZero n] (τ : Reprice.Task (Ordinary.Name p S) n) (z : Cabinet F)
    (K : Matrix (Fin n) (Fin n) F) (M : (Fin n → F) →ₗ[F] (Fin n → F))
    (s : Raise.Batch F) (out : Raise.Done F) (op : Sparse.Diagonal F)
    (labels : Mem ℕ) : Prop where
  count : out.2.1.1 ≤ 10*n
  pages : out.2.2.1.1 ≤ 6*s.rows
  tint : readColors n out.1 = shade n z
  result : ∃ ν G D, Refreshed τ ν z K M s out G D labels ∧ ∀ i, Line op G i

set_option maxHeartbeats 1200000 in
theorem Sliced.revised [NeZero n] (e : Sliced τ z K M x s α Q B D)
    (u : Roots (Recording.label τ) (currentPin n z) (shade n z)
      (evalAt n z.1.1.1.2) (piles n z) K M)
    (t : Separate (Restart.realm τ) (currentPin n z) (piles n z))
    (l₀ : leafValues n x = leafPrice n z) (d₀ : s.rows ≤ n)
    (v : shade n z = rowBits n s.rows)
    (lab : ∀ i, labels i.val = (Recording.label τ i).val)
    (h : BoardReady τ A (s.oldCost p c) L J l s α Q B)
    (m : Observe J (chosen p s.input.old) (chosen p s.input.next))
    (r₀ : exposedPairs s (Branched.layout τ)) (issuer : Issuer F) (g : Solves solver) :
    Holds A (s.newCost p c) L J S (Branched.layout τ) s.rows s.input.1 l (s.done solver).1 ∧
    Revised τ z K (Gauge.relabel M (changeOf τ x (slips z))) s (s.done solver)
      (Review.output solver s.run).2.2 labels := by
  obtain ⟨w,β,P,A₁,G,C,O,y⟩ := h.renewed m r₀ issuer g
  obtain ⟨ν,e₀,h₀⟩ := make_toll w.cost u (fun _ a => y.off_value e h.sites u t l₀ a)
  obtain ⟨μ,a,b⟩ := toll_names e₀ h₀
  obtain ⟨_,z₀⟩ := e.linked h y
  exact ⟨w,y.count,y.pages,e.tint y,μ,G,C*D,z₀.refresh y.joined.sites u t a b lab d₀
    y.sound (posted_direct w ((e.tint y).trans v)) v (e.time_new y),y.joined.rows⟩

end

/-! Identify the map before the empty exchange directly on the peeled tape. -/
theorem before_change [NeZero n] (q : (Repair.printed z).1.1 = n)
    (e : Proper n z)
    (u : Roots (Recording.label τ) (currentPin n z) (shade n z)
      (evalAt n z.1.1.1.2) (piles n z) K M)
    (c : Separate (Set.range (Branched.layout τ).leg) (currentPin n z) (piles n z))
    (f : leafValues n x = leafPrice n z) (j : readColors n x = shade n z)
    (r₀ : readable n x = Uncut.change K M)
    (h : Holds A w L J S (Branched.layout τ) d v l x)
    (tw : Branched.Twin (Branched.layout τ) (shades n x)) :
    Old.basis n (prior n z x).2 (prior n z x).2.1 = Gauge.relabel M (changeOf τ x (slips z)) := by
  obtain ⟨_,i⟩ := detach q e u c f j r₀
  obtain ⟨_,m⟩ := (strip i h tw).2.1
  obtain ⟨_,_,_,k,w,_⟩ := m.saved
  exact (Actual.Old.final_basis k.taped m.size).trans w

end NR53.Repair.Actual.Middle
