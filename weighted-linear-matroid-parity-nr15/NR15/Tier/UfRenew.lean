import NR15.Tier.UeSummary
import NR53.TieLabMidTrialEntry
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


open Substitute.Pool Phys.Uncut Phys.Uncut.Timeline.Track
variable {O : Form F (Fin n → F)} {op : Sparse.Diagonal F}
  {c : Fin p → ℤ} {solver : Sparse.Input F → Sparse.Stage F}

theorem BoardReady.hot_record [NeZero n] (t : BoardReady τ A (s.oldCost p c) L J l s α Q B)
    (u : Observe J (chosen p s.input.old) (chosen p s.input.next))
    (m : exposedPairs s (Branched.layout τ)) (issuer : Issuer F) (g : HotSolves solver) :
    Record (Branched.layout τ) α B Q (shades n s.start) (s.run.start n) s.tape 0
      (leafValues n (s.changes solver).1) (s.changes solver).2.1 0 (s.changes solver).2.1.1
      (Review.hot_output solver s.run).2.2 := by
  have e := t.prepared u m
  have w := e.hot_maps (solver:=solver)
  obtain ⟨Y,k⟩ := t.tape.kept
  have v := (e.hot_partitioned issuer g).hot_record issuer g w.1 k t.tape.raw t.sites.closed
    (Branched.sign_odd (readColors n s.start)) (fun i _ => t.rise i)
  have f : s.run.file.tape.1 = α.nodes := t.tape.size
  rw [offsetSize,zero_add,← f,w.2.2,w.2.1,Nat.sub_zero] at v
  exact v

set_option maxHeartbeats 720000 in
theorem BoardReady.hot_renewed [NeZero n] (t : BoardReady τ A (s.oldCost p c) L J l s α Q B)
    (u : Observe J (chosen p s.input.old) (chosen p s.input.next))
    (m : exposedPairs s (Branched.layout τ)) (issuer : Issuer F) (g : HotSolves solver) :
    Holds A (s.newCost p c) L J S (Branched.layout τ) s.rows s.input.1 l (s.changes solver).1 ∧
    ∃ β P A₁ G D O, Renewed s (Branched.layout τ) α β Q P B A₁ G D O
      (s.changes solver) (Review.hot_output solver s.run).2.2 := by
  have z := t.hot_record u m issuer g
  have e := t.prepared u m
  have y (i) (b : i ∉ α.zone) :
      leafValues n (s.changes solver).1 i = s.run.start n i := (e.hot_free issuer g i b).1
  have h (i) (b : i ∉ α.zone) :
      s.start.2 i.val = (s.changes solver).1.2 i.val := (t.fixed _ b).trans (y _ b).symm
  obtain ⟨β,P,A₁,G,D,O,k⟩ := join_record z t.sites t.twin (Branched.sign_odd _) (fun i b =>
    ⟨(t.tape.other i b).trans (h _ b),(e.hot_free issuer g i b).2⟩)
  have x := board_correct t.direct k.rows t.twin k.motion.gauge
  have w := e.hot_bounds issuer g
  rw [t.rows,e.width] at w
  obtain ⟨C,side,b,o,f⟩ := t.holds.form
  rw [← same_board o] at b
  have a : side = readColors n s.start := (funext o.color).symm
  rw [a] at f
  exact ⟨⟨t.holds.names,t.holds.mask,⟨_,_,k.motion.gauge.base b,x,f⟩,
    charged (t.rates u) t.sites z.fees y⟩,β,P,A₁,G,D,O,k,same_board x,h,
    z.duration_le t.tape.size y,rfl,e.hot_sound issuer g,w.1,w.2⟩

set_option maxHeartbeats 1200000 in
theorem Sliced.hot_revised [NeZero n] (e : Sliced τ z K M x s α Q B D)
    (u : Roots (Recording.label τ) (currentPin n z) (shade n z)
      (evalAt n z.1.1.1.2) (piles n z) K M)
    (t : Separate (Restart.realm τ) (currentPin n z) (piles n z))
    (l₀ : leafValues n x = leafPrice n z) (d₀ : s.rows ≤ n)
    (v : shade n z = rowBits n s.rows)
    (lab : ∀ i, labels i.val = (Recording.label τ i).val)
    (h : BoardReady τ A (s.oldCost p c) L J l s α Q B)
    (m : Observe J (chosen p s.input.old) (chosen p s.input.next))
    (r₀ : exposedPairs s (Branched.layout τ)) (issuer : Issuer F) (g : HotSolves solver) :
    Holds A (s.newCost p c) L J S (Branched.layout τ) s.rows s.input.1 l (s.changes solver).1 ∧
    Revised τ z K (Gauge.relabel M (changeOf τ x (slips z))) s (s.changes solver)
      (Review.hot_output solver s.run).2.2 labels := by
  obtain ⟨w,β,P,A₁,G,C,O,y⟩ := h.hot_renewed m r₀ issuer g
  obtain ⟨ν,e₀,h₀⟩ := make_toll w.cost u (fun _ a => y.off_value e h.sites u t l₀ a)
  obtain ⟨μ,a,b⟩ := toll_names e₀ h₀
  obtain ⟨_,z₀⟩ := e.linked h y
  exact ⟨w,y.count,y.pages,e.tint y,μ,G,C*D,z₀.refresh y.joined.sites u t a b lab d₀
    y.sound (posted_direct w ((e.tint y).trans v)) v (e.time_new y),y.joined.rows⟩


end NR53.Repair.Actual.Middle
