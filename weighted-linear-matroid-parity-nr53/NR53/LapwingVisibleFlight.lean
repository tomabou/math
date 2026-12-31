import NR53.LapwingVisibleReads
import NR53.DunlinAtlasRebase
import NR53.DunlinWavePosted
import NR53.DunlinWaveOpen
import NR53.LapwingPaintChoice
import NR53.LapwingFlightStart

/-! Track the selected real labels of the completed basis at each reversal. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Ledger
section
open Matrix Finset Module Skew Crop NR53.Branched Wedge.Recover
open scoped Classical symmDiff
variable {F V : Type} [Field F] [DecidableEq F] [Fintype V] [DecidableEq V]
  {n m t r p h : ℕ} {e : Fin m ↪ Fin n} {f : Fin t ↪ Fin m}
  {S T : Selection r} {J K J₀ J₁ : Selection p}
  {A : Mat F r p} {w : Fin p → ℤ} {L : Prices r h}
  {τ : Reprice.Task (Ordinary.Name p S) m}
  {τ' : Reprice.Task (Ordinary.Name p T) t}
  {D D' : V → Act F n} {c : Upper (Fin m)} {c' : Upper (Fin t)}
  {root ρ φ : Fin m → Fin m} {π χ q q' : Fin m → ℤ}
  {Q Q' : FamilyOut F (Fin m)} {β : Spin.Structure (Fin m)}
  {B₀ B₁ E : Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F)}
  {M N H : Form F (Fin m → F)}
  {Z W : List (Fin m)} {y : Ext F (Fin m → F)} {a b : ℤ}
  {G : Ext F (Fin t → F) ≃ₗ[F] Ext F (Fin t → F)}
variable {o : Atlas F V n r p}
open Skew.Hubs Front Phys NR53.Branched.Rescan.Period Recovery.Extract
variable {I G₀ : Type} [Fintype I] {W₀ : Family F (Fin m) I}
  {R : Hubs W₀ G₀} {x : Cabinet F} {P : G₀ → FamilyOut F (Fin m)}
  {g₀ : Fin m → Prop}
open Substitute.Pool Ordinary
variable {i : Fin p} {stock : Stock F} {addr : Addr} {lit : Mem Bool}
variable {ρ₁ φ₁ : Fin t → Fin t} {π₁ χ₁ : Fin t → ℤ} {Q₁ : FamilyOut F (Fin t)}

set_option maxHeartbeats 1300000 in
theorem Atlas.Sound.advance_read
    (u : o.Sound A w L J τ e D c root ρ π q χ Q B₀ M)
    (r₀ : Upper.Reversal c ρ φ π q χ B₀ M a b y Z W q' Q' B₁ N H)
    (nz : vac (M.C (term F W.reverse * y)) ≠ 0)
    (out : ∀ i ∈ W, i ∉ c.zone)
    (act : Change e o.base D D' H Z) (sub : T ⊆ S)
    (addr : Restart.Maps τ' ((Branched.layout τ).restrict sub) f)
    (fr : UpperFrame f c c') (tr : Tracks f B₁ G)
    (nm : UpperFile.Wave.Named τ' c' φ₁) (lb : Refill.Labels φ₁ ρ₁ c')
    (display : Upper.Display true c' ρ₁ π₁ (q' ∘ f) χ₁ Q₁ G (N.pull (incl F f)))
    (s : Synced (f.trans e) o.base D' c' ρ₁ π₁ χ₁)
    (fees : π₁ = twist (Z++W) π ∘ f)
    (o₁ : ∀ i, χ₁ i % 2 = 1) (un : c'.uniform χ₁)
    (ext : ∀ i ∉ c.zone, q' i = twist W q i)
    (singles : ∀ i, i ∈ W ↔ i ∈ (Branched.layout τ).cuts T)
    (fee : a + weight q W = 0)
    (ref : 2 * cost w J₀ = 2 * cost w J + o.offset D)
    (feas : Feasible A w L J₀ S) :
    ∃ J' J₁, o.Sound A w L J' τ' (f.trans e) D' c' φ₁ ρ₁ π₁ (q' ∘ f) χ₁ Q₁ G
      (N.pull (incl F f)) ∧ 2 * cost w J₁ = 2 * cost w J' + o.offset D' ∧
        Tight A w L J₀ S J₁ T ∧ Feasible A w L J₁ T ∧
        o.Reads J τ {i | i ∈ Z} J' ∧ J₁ ∩ o.visible = J' ∩ o.visible := by
  obtain ⟨K,v⟩ := u.used r₀.changes r₀.subset out singles
  have j := u.rebase r₀ nz out act sub addr fr tr nm lb display s fees o₁ un ext v
  obtain ⟨J₁,basis,ref₁,eq⟩ := j.marked_basis
  have h := reference_step u.rates ref ref₁ u.synced act s.valid o.nodup
    (by
      have eq : @List.toFinset V (fun a b => Classical.propDecidable (a = b)) =
          @List.toFinset V (inferInstanceAs (DecidableEq V)) :=
        congrArg (@List.toFinset V) (Subsingleton.elim _ _)
      rw [eq,o.total])
    r₀.nodup out v (by rw [r₀.price]; exact fee) (fun i v => u.outside _ (out i v)) sub feas basis
  exact ⟨_,_,j,ref₁,h.1,h.2,u.reads singles v,eq⟩

end

/-! Identify the visible changes in the very same update as the stored lower ledger. -/
section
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
theorem Atlas.Sound.posted_read
    (u : o.Sound K costs L J τ e D c root ρ π p (signs s) P₀ A₀ A)
    (entry : Stored v e o.base D k)
    (ref : 2 * cost costs J₀ = 2 * cost costs J + o.offset D)
    (feas : Feasible K costs L J₀ S)
    (idx : Restart.Reindexed τ sub z x.bitAt g τ')
    (hw : W = Rescan.Period.singles (removed (Restart.Units τ) U))
    (out : ∀ i ∈ W, i ∉ c.zone)
    (nz : vac (A.C (term F W.reverse * t)) ≠ 0)
    (fee : w + weight p W = 0)
    (ins : Upper.Installed (x.job.session (Equiv.refl (Fin x.width))) c ρ ρ' π p
      (signs s) A₀ A w b t Z W q P₁ A₁ C H)
    (next : Next x c root' ρ' (twist (Z++W) π) q (switched s (Z++W)) P₁ A₁ C H)
    (outside : ∀ i ∉ c.hidden, root' i = root i)
    (pack : Repacked x (x.updateAt z) c root' (twist (Z++W) π) q
      (switched s (Z++W)) A₁ C g φ a Q G f T) :
    ∃ D' J' J₁, Stored (Ledger.order v (x.updateAt z) x.answer).run (g.trans e) o.base D' (k+1) ∧
      o.Sound K costs L J' τ' (g.trans e) D' a φ φ (leafFees _ (x.packAt (x.updateAt z)).table)
        (q ∘ g) (tones _ (x.packAt (x.updateAt z)).rows) Q G (C.pull (incl F g)) ∧
      2 * cost costs J₁ = 2 * cost costs J' + o.offset D' ∧
      Tight K costs L J₀ S J₁ U ∧ Feasible K costs L J₁ U ∧
      o.Reads J τ {i | i ∈ Z} J' ∧ J₁ ∩ o.visible = J' ∩ o.visible := by
  obtain ⟨D',store,sync,act⟩ := update_wave entry u.synced ins next pack out
  have names := pack.named (u.names.change u.labels next.labels ins.reversal.changes outside) idx
  have l (i : Fin x.width) : i ∈ W ↔ i ∈ (Branched.layout τ).cuts U := by
    rw [hw,singles_mem,removed_iff,Layout.single]
    rfl
  obtain ⟨J',J₁,r⟩ := u.advance_read ins.reversal nz out act sub idx.pair pack.print.frame
    pack.print.tracks names pack.print.labels pack.shown sync pack.fees (sign_odd _)
    pack.uniform ins.outside l fee ref feas
  exact ⟨D',J',J₁,store,r⟩

/-! Keep the mask of the issued search when rebuilding the upper forest. -/
set_option maxHeartbeats 2100000 in
theorem Atlas.Sound.open_read
    (u : o.Sound K costs L J τ e D c root ρ π p (signs s) P₀ A₀ A)
    (entry : Stored v e o.base D k)
    (ref : 2 * cost costs J₀ = 2 * cost costs J + o.offset D)
    (feas : Feasible K costs L J₀ S)
    (idx : Restart.Reindexed τ sub z x.bitAt g τ')
    (ask : Requesting x r c root ρ π p s P₀ A₀ A Δ (removed (Restart.Units τ) U))
    (large : LargeBlocks c root) (times : Lengths c root len)
    (lit : ∀ i, s (Restart.Units τ i) = true) (sz : z.size = x.width)
    {rows N : ℕ} (supply : Wave.Stock x s M D₀ rows N) :
    ∃ w b t root' ρ' Z q P₁ A₁ C H φ a Q G f T,
      let W := Rescan.Period.singles (removed (Restart.Units τ) U)
      Upper.Installed (x.job.session (Equiv.refl (Fin x.width))) c ρ ρ' π p
        (signs s) A₀ A w b t Z W q P₁ A₁ C H ∧
      Next x c root' ρ' (twist (Z++W) π) q (switched s (Z++W)) P₁ A₁ C H ∧
      (∀ i ∉ c.hidden, root' i = root i) ∧ Chose Δ c.zone A₀ t ∧ Eligible x M D₀ Z ∧
      Repacked x (x.updateAt z) c root' (twist (Z++W) π) q
        (switched s (Z++W)) A₁ C g φ a Q G f T ∧ Reissued x z len τ' φ a ∧
      ∃ D' J' J₁, Stored (Ledger.order v (x.updateAt z) x.answer).run (g.trans e) o.base D' (k+1) ∧
      o.Sound K costs L J' τ' (g.trans e) D' a φ φ (leafFees _ (x.packAt (x.updateAt z)).table)
        (q ∘ g) (tones _ (x.packAt (x.updateAt z)).rows) Q G (C.pull (incl F g)) ∧
      2 * cost costs J₁ = 2 * cost costs J' + o.offset D' ∧
      Tight K costs L J₀ S J₁ U ∧ Feasible K costs L J₁ U ∧
      o.Reads J τ Δ J' ∧ J₁ ∩ o.visible = J' ∩ o.visible := by
  obtain ⟨w,b,t,y,h₀,fee,nz,ch⟩ := ask.chosen
  have r := ask.ready
  obtain ⟨root',ρ',Z,q,P₁,A₁,C,H,ins,next,_,out⟩ := r.act h₀ fee nz ch
  have eq (i : Fin x.width) : i ∈ Z ↔ i ∈ Δ :=
    (ins.reversal.mask ch i).trans ⟨And.right,fun d => ⟨r.contained d,d⟩⟩
  have partners : Refill.Partners c.zone := by rw [u.names.zone]; exact realm_partners τ
  have el := r.eligible partners h₀ fee nz ch supply.compact supply.padded
    supply.uses supply.bounded (List.nodup_append.mp ins.reversal.nodup).1 eq
  obtain ⟨φ,a,Q,G,f,T,pack,port⟩ := r.reopen u.names large times lit rfl ins next
    out ch idx sz el
  have z₁ := u.posted_read entry ref feas idx rfl r.outside nz fee ins next out pack
  rw [show {i | i ∈ Z} = Δ from Set.ext eq] at z₁
  exact ⟨w,b,t,root',ρ',Z,q,P₁,A₁,C,H,φ,a,Q,G,f,T,ins,next,out,ch,el,pack,port,
    z₁⟩

/-! The issued answer and the represented selection agree after applying its chosen support. -/
section

structure ReadFlight (o : Atlas F V n d m) (K : Mat F d m)
    (costs : Fin m → ℤ) (L : Prices d h) (J₀ : Selection m)
    (v : Log F) (k : ℕ) (x : Wave F) (S : Selection d)
    (answer : Answer) (b₀ : Addr) (head len : Mem ℕ) (M : Mem (Pile F))
    (D₀ rank maxH width span tick N : ℕ) (opt : ℕ × ℕ × Bool) : Prop where
  subset : chosen d answer.2 ⊆ S
  feas : Feasible K costs L J₀ S
  window : WindowBounds x.width m rank width span tick N opt
  data : ∃ (τ : Reprice.Task (Ordinary.Name m S) x.width) (e : Fin x.width ↪ Fin n)
      (D : V → Act F n) (J : Selection m) (c : Upper (Fin x.width)),
      ∃ root ρ π p s Q G A Δ,
    o.Lit J (fun i => s ((Branched.layout τ).leg (i,false)) = true) ∧
    o.Reads J τ Δ (chosen m answer.1) ∧
    Branched.Names (Branched.layout τ) b₀ ∧
    (∀ j : ↥S, head (τ.fst (.inr j)).val = (τ.snd (.inr j)).val) ∧
    Stored v e o.base D k ∧ 2 * cost costs J₀ = 2 * cost costs J + o.offset D ∧
    o.Sound K costs L J τ e D c root ρ π p (signs s) Q G A ∧
    Requesting x false c root ρ π p s Q G A Δ
      (removed (Restart.Units τ) (chosen d answer.2)) ∧
    GateFacts τ π p s A ∧ LargeBlocks c root ∧ Lengths c root len ∧ Timed c len ∧
    Wave.Stock x s M D₀ rank N ∧
    5*Fintype.card {i // s i = true} ≤ opt.1^12 ∧
    ∃ lit, Carried lit s maxH span tick len x.job.1 ∧
      ∀ i : Fin x.width, x.cut i.val = true → lit i.val = true

variable (u : ReadFlight o K costs L J₀ v k x S answer b₀ head len M D₀ rank maxH width span tick N opt)
include u

theorem ReadFlight.flight :
    InFlight o K costs L J₀ v k x S answer b₀ head len M D₀ rank maxH width span tick N opt := by
  obtain ⟨τ,e,D,J,c,root,ρ,π,p,s,Q,G,A,Δ,_,_,a⟩ := u.data
  exact ⟨u.subset,u.feas,u.window,τ,e,D,J,c,root,ρ,π,p,s,Q,G,A,Δ,a⟩

end

end

end NR53.Wedge.Spin.Deferred.Ledger
