import NR53.LapwingFlightValid
import NR53.DunlinWavePosted
import NR53.DunlinWaveOpen
import NR53.LapwingFlightLanded

/-! With both words empty the physical update preserves every virtual pin and the visible pair set. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Ledger
open NR53.Branched NR53.Branched.UpperFile NR53.Branched.UpperFile.Wave
open Matrix Finset Skew Wedge Spin Spin.Deferred Front
variable {F : Type} [Field F] [DecidableEq F] {α : Addresses}
variable {x : Wave F}
variable {r : Bool} {root ρ ρ' : Fin x.width → Fin x.width}
  {c : Upper (Fin x.width)} {π p q : Fin x.width → ℤ} {s : Fin x.width → Bool}
  {Δ : Set (Fin x.width)} {Z W : List (Fin x.width)} {w b : ℤ}
  {P₀ P₁ : FamilyOut F (Fin x.width)}
  {A C H : Form F (Fin x.width → F)}
  {A₀ A₁ : Ext F (Fin x.width → F) ≃ₗ[F] Ext F (Fin x.width → F)}
  {t y : Ext F (Fin x.width → F)}
open Crop
variable {V : Type} [Fintype V] {n k : ℕ} {B : Base V n} {D : V → Act F n}
  {v : Log F} {e : Fin x.width ↪ Fin n}
  
open Phys Refill Rescan.Period Recovery.Extract
open scoped Classical symmDiff
variable [DecidableEq V] {m d h : ℕ} {S U : Selection d}
  {τ : Reprice.Task (Ordinary.Name m S) x.width}
  {sub : U ⊆ S} {z : Restart.Labels} {root' : Fin x.width → Fin x.width}
  {M : Mem (Pile F)} {D₀ : ℕ} {len : Mem ℕ}
  {o : Atlas F V n d m} {K : Mat F d m} {costs : Fin m → ℤ} {L : Prices d h}
  {J J₀ : Selection m}
  {g : Fin (z.width x.bitAt) ↪ Fin x.width}
  {τ' : Reprice.Task (Ordinary.Name m U) (z.width x.bitAt)}
  {φ : Fin (z.width x.bitAt) → Fin (z.width x.bitAt)}
  {a : Upper (Fin (z.width x.bitAt))} {Q : FamilyOut F (Fin (z.width x.bitAt))}
  {G : Ext F (Fin (z.width x.bitAt) → F) ≃ₗ[F] Ext F (Fin (z.width x.bitAt) → F)}
  {f : Fin (z.width x.bitAt) → Fin (z.width x.bitAt)}
  {T : Fin (z.width x.bitAt) → FamilyOut F (Fin (z.width x.bitAt))}
open NR53.Branched.Rescan.Period.Bound Substitute.Pool Ordinary
variable {answer : Answer} {opt : ℕ × ℕ × Bool} {rank maxH width span tick N : ℕ}
  {head : Mem ℕ} {b₀ : Addr} {lit : Mem Bool}

set_option maxHeartbeats 1500000 in
theorem Atlas.Sound.posted_idle
    (u : o.Sound K costs L J τ e D c root ρ π p (signs s) P₀ A₀ A)
    (entry : Stored v e o.base D k)
    (ref : 2 * cost costs J₀ = 2 * cost costs J + o.offset D)
    (same : U = S)
    (idx : Restart.Reindexed τ sub z x.bitAt g τ')
    (nil : Z = []) (free : W = [])
    (out : ∀ i ∈ W, i ∉ c.zone)
    (nz : vac (A.C (term F W.reverse * t)) ≠ 0)
    (ins : Upper.Installed (x.job.session (Equiv.refl (Fin x.width))) c ρ ρ' π p
      (signs s) A₀ A w b t Z W q P₁ A₁ C H)
    (next : Next x c root' ρ' (twist (Z++W) π) q (switched s (Z++W)) P₁ A₁ C H)
    (outside : ∀ i ∉ c.hidden, root' i = root i)
    (pack : Repacked x (x.updateAt z) c root' (twist (Z++W) π) q
      (switched s (Z++W)) A₁ C g φ a Q G f T) :
    ∃ D', (∀ v, (D' v).pin = (D v).pin) ∧ Stored (Ledger.order v (x.updateAt z) x.answer).run (g.trans e) o.base D' (k+1) ∧
      o.Sound K costs L J τ' (g.trans e) D' a φ φ (leafFees _ (x.packAt (x.updateAt z)).table)
        (q ∘ g) (tones _ (x.packAt (x.updateAt z)).rows) Q G (C.pull (incl F g)) ∧
      2 * cost costs J₀ = 2 * cost costs J + o.offset D' := by
  obtain ⟨D',store,sync,act⟩ := update_wave entry u.synced ins next pack out
  have names := pack.named (u.names.change u.labels next.labels ins.reversal.changes outside) idx
  have turn (v : V) : (D' v).pin = (D v).pin := by
    obtain ⟨_,_,_,t⟩ := u.synced.hit v
    have h := (u.synced.valid v).held.current
    obtain ⟨i,pin⟩ := t.reach h
    by_contra bad
    have m := (act.mask v i (pin.symm ▸ h)).mpr
      ((Upper.turn_mem _ _ _).mpr ⟨Ne.symm bad,Or.inl pin⟩)
    simp [nil] at m
  have vis (i : Fin x.width) :
      i ∈ (Branched.layout τ).used ∅ U ↔ i ∈ Z++W ∧ i ∉ c.hidden := by
    rw [nil,free,same,Layout.used,List.mem_append,Layout.real,Layout.single]
    simp
  have j := u.rebase ins.reversal nz out act sub idx.pair pack.print.frame
    pack.print.tracks names pack.print.labels pack.shown sync pack.fees (sign_odd _)
    pack.uniform ins.outside vis
  have ee : J ∆ ∅ = J := by ext i; simp [Finset.mem_symmDiff]
  rw [ee] at j
  refine ⟨_,turn,store,j,?_⟩
  simpa only [Atlas.offset,amounts,turn] using ref

/-! The empty request preserves the visible set, the original reference, and every virtual pin in the ledger. -/
set_option maxHeartbeats 2100000 in
theorem Atlas.Sound.open_idle
    (u : o.Sound K costs L J τ e D c root ρ π p (signs s) P₀ A₀ A)
    (entry : Stored v e o.base D k)
    (ref : 2 * cost costs J₀ = 2 * cost costs J + o.offset D)
    (same : U = S)
    (idx : Restart.Reindexed τ sub z x.bitAt g τ')
    (ask : Requesting x r c root ρ π p s P₀ A₀ A ∅ (removed (Restart.Units τ) U))
    (large : LargeBlocks c root) (times : Lengths c root len)
    (lit : ∀ i, s (Restart.Units τ i) = true) (sz : z.size = x.width)
    {rows N : ℕ} (supply : Wave.Stock x s M D₀ rows N) :
    ∃ w b t root' ρ' Z q P₁ A₁ C H φ a Q G f T,
      let W := Rescan.Period.singles (removed (Restart.Units τ) U)
      Z = [] ∧ W = [] ∧ Upper.Installed (x.job.session (Equiv.refl (Fin x.width))) c ρ ρ' π p
        (signs s) A₀ A w b t Z W q P₁ A₁ C H ∧
      Next x c root' ρ' (twist (Z++W) π) q (switched s (Z++W)) P₁ A₁ C H ∧
      (∀ i ∉ c.hidden, root' i = root i) ∧ Chose ∅ c.zone A₀ t ∧ Eligible x M D₀ Z ∧
      Repacked x (x.updateAt z) c root' (twist (Z++W) π) q
        (switched s (Z++W)) A₁ C g φ a Q G f T ∧ Reissued x z len τ' φ a ∧
      ∃ D', (∀ v, (D' v).pin = (D v).pin) ∧ Stored (Ledger.order v (x.updateAt z) x.answer).run (g.trans e) o.base D' (k+1) ∧
      o.Sound K costs L J τ' (g.trans e) D' a φ φ (leafFees _ (x.packAt (x.updateAt z)).table)
        (q ∘ g) (tones _ (x.packAt (x.updateAt z)).rows) Q G (C.pull (incl F g)) ∧
      2 * cost costs J₀ = 2 * cost costs J + o.offset D' := by
  obtain ⟨w,b,t,y,h₀,fee,nz,ch⟩ := ask.chosen
  have r := ask.ready
  obtain ⟨root',ρ',Z,q,P₁,A₁,C,H,ins,next,_,out⟩ := r.act h₀ fee nz ch
  have eq (i : Fin x.width) : i ∈ Z ↔ i ∈ (∅ : Set (Fin x.width)) :=
    (ins.reversal.mask ch i).trans ⟨And.right,fun d => ⟨r.contained d,d⟩⟩
  have partners : Refill.Partners c.zone := by rw [u.names.zone]; exact realm_partners τ
  have el := r.eligible partners h₀ fee nz ch supply.compact supply.padded
    supply.uses supply.bounded (List.nodup_append.mp ins.reversal.nodup).1 eq
  obtain ⟨φ,a,Q,G,f,T,pack,port⟩ := r.reopen u.names large times lit rfl ins next
    out ch idx sz el
  have nil : Z = [] := List.eq_nil_iff_forall_not_mem.mpr fun i m => (eq i).mp m
  have free : Rescan.Period.singles (removed (Restart.Units τ) U) = [] := by
    refine List.eq_nil_iff_forall_not_mem.mpr ?_
    intro i
    rw [singles_mem,removed_iff,same]
    simp
  exact ⟨w,b,t,root',ρ',Z,q,P₁,A₁,C,H,φ,a,Q,G,f,T,nil,free,ins,next,out,ch,el,pack,port,
    u.posted_idle entry ref same idx nil free r.outside nz ins next out pack⟩

/-! A condition on the displayed pair set and the virtual pins is carried through an empty physical exchange. -/
section

structure Boundary (o : Atlas F V n d m) (K : Mat F d m)
    (costs : Fin m → ℤ) (L : Prices d h) (J₀ : Selection m)
    (v : Log F) (k : ℕ) (x : Wave F) (S : Selection d)
    (answer : Answer) (b₀ : Addr) (head len : Mem ℕ) (M : Mem (Pile F))
    (D₀ rank maxH width span tick N : ℕ) (opt : ℕ × ℕ × Bool)
    (P₀₀ : Selection m → (V → Fin n) → Prop) : Prop where
  same : chosen d answer.2 = S
  feas : Feasible K costs L J₀ S
  window : WindowBounds x.width m rank width span tick N opt
  data : ∃ (τ : Reprice.Task (Ordinary.Name m S) x.width) (e : Fin x.width ↪ Fin n)
      (D : V → Act F n) (J : Selection m) (c : Upper (Fin x.width)),
      ∃ root ρ π p s Q G A,
    P₀₀ J (fun v => (D v).pin) ∧
    Branched.Names (Branched.layout τ) b₀ ∧
    (∀ j : ↥S, head (τ.fst (.inr j)).val = (τ.snd (.inr j)).val) ∧
    Stored v e o.base D k ∧ 2 * cost costs J₀ = 2 * cost costs J + o.offset D ∧
    o.Sound K costs L J τ e D c root ρ π p (signs s) Q G A ∧
    Requesting x false c root ρ π p s Q G A ∅
      (removed (Restart.Units τ) (chosen d answer.2)) ∧
    GateFacts τ π p s A ∧ LargeBlocks c root ∧ Lengths c root len ∧ Timed c len ∧
    Wave.Stock x s M D₀ rank N ∧
    5*Fintype.card {i // s i = true} ≤ opt.1^12 ∧
    ∃ lit, Carried lit s maxH span tick len x.job.1 ∧
      ∀ i : Fin x.width, x.cut i.val = true → lit i.val = true

structure Docked (o : Atlas F V n d m) (K : Mat F d m)
    (costs : Fin m → ℤ) (L : Prices d h) (J₀ : Selection m)
    (v : Log F) (k : ℕ) (answer : Answer) (y : Reentry F)
    (rank maxH N : ℕ) (opt : ℕ × ℕ × Bool)
    (P₀₀ : Selection m → (V → Fin n) → Prop) : Prop where
  feasible : Feasible K costs L J₀ (chosen d answer.2)
  data : ∃ (τ : Reprice.Task (Ordinary.Name m (chosen d answer.2)) y.width)
      (e : Fin y.width ↪ Fin n) (D : V → Act F n) (J : Selection m)
      (c : Upper (Fin y.width)), ∃ φ q P G C,
    P₀₀ J (fun v => (D v).pin) ∧
    SurfaceData τ y.source c q C ∧ Restart.Marks τ y.flags ∧ Restart.UniformGate τ y.source.rows ∧
    Stored v e o.base D k ∧ 2 * cost costs J₀ = 2 * cost costs J + o.offset D ∧
    o.Sound K costs L J τ e D c φ φ (leafFees y.width y.source.table)
      q (tones y.width y.source.rows) P G C ∧
    InPort y.source τ y.addr φ y.hidden y.ranges c ∧ Lengths c φ y.lengths ∧
    Bound.Face y.source φ c (Spin.physical (forestForm C G)) q P G ∧
    Flip.Encodes y.source.table.1 (Spin.physical (forestForm C G)) (rowBits y.width y.source.rows) ∧
    c.Lasting φ (tones y.width y.source.rows) ∧
    Reduce.Peel.Wide y.width y.source.tape ∧ y.source.count ≤ 100*N ∧
    Timed c y.lengths ∧
    ((chosen d answer.2).Nonempty →
      ∃ (U V₀ : Type) (_ : Fintype U) (_ : Fintype V₀)
        (D₀ : Family F (Fin y.width) U) (R : Hubs D₀ V₀)
        (pieces : V₀ → FamilyOut F (Fin y.width)),
        y.Armed (a₁:=answer) τ (completed φ τ) C P opt rank maxH N R pieces)

variable {R₀ : Selection m → (V → Fin n) → Prop} {y₀ : Reentry F}

end

end NR53.Wedge.Spin.Deferred.Ledger
