import NR15.Tier.UfLower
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

theorem Sliced.hot_result [NeZero n] (e : Sliced τ z K M x s α Q B D)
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
    ∃ ν G D', Refreshed τ ν z K (Gauge.relabel M (changeOf τ x (slips z)))
      s (s.changes solver) G D' labels ∧
      (∀ i, Line (Review.hot_output solver s.run).2.2 G i) ∧
      Internal (currentPin n z) D' := by
  obtain ⟨q,rev⟩ := e.hot_revised u t l₀ d₀ v lab h m r₀ issuer g
  obtain ⟨ν,G,D',p₀,f⟩ := rev.result
  exact ⟨q,ν,G,D',p₀,f,(p₀.option 0 (fun _ _ => 0)).localD⟩

theorem Proper.over_heads (a : Proper n z) (k : Internal (currentPin n z) D)
    (i j : Fin n)
    (h : (batch n d p cap v old newer z x).heads i.val ≠
         (batch n d p cap v old newer z x).heads j.val) : D i j = 0 := by
  by_contra g
  exact h ((a i).trans ((congrArg Fin.val (k i j g)).trans (a j).symm))

def hot_decision (solver : Sparse.Input F → Sparse.Stage F) (s : Raise.Batch F) :=
  (s.changes solver,(Review.hot_output solver s.run).2.2)

def apply_rows (n : ℕ) (z : Cabinet F) (x : Tableau F) (out : Raise.Done F)
    (op : Sparse.Diagonal F) (R : ℕ) (Z : Grid F) :=
  Transit.transfer R (incoming n z x) (Transit.future n out.2) op Z

theorem apply_rows_eq (u : Rows (Transit.axisRow n Z) R D
    (hot_workplace solver n z x s labels R Z).1) (b : ℕ) (hb : b < R) :
    Transit.axisRow n (apply_rows n z x (s.changes solver)
      (Review.hot_output solver s.run).2.2 R Z) b = D *ᵥ Transit.axisRow n Z b :=
  u.2 b hb

section
variable {I : Type*} {δ : ℝ} {U : I → ℝ} {a : I → Raise.Batch F}
  {m j r₀ : I → ℕ} {Z₀ : I → Cabinet F} {X₀ : I → Tableau F}
  {o : I → Raise.Done F} {P₀ : I → Sparse.Diagonal F} {V₀ : I → Grid F}

theorem paced_hot_decision (h : ∀ i, Raise.Smooth (a i)) (g : HotSolves solver) :
    Paced F a (fun i => hot_decision solver (a i))
      (fun i => (a i).measure) (fun i => (a i).delay) :=
  (Raise.sprint g h).pair (Raise.sprint_run g h).snd.snd

theorem paid_apply_rows (h : 0 < δ) (g : ∀ i, ReaderReady (m i) (Z₀ i)
      (prior (m i) (Z₀ i) (X₀ i)).1 (prior (m i) (Z₀ i) (X₀ i)).2)
    (b : ∀ i, ReadShape (m i) (j i) (Z₀ i) (X₀ i))
    (w : ∀ i, (o i).2.2.1.1 ≤ 6*j i)
    (t : ∀ i, ReadBill δ (m i) (Z₀ i) (X₀ i) (U i))
    (k : ∀ i, migration (m i) (r₀ i) (j i) ≤ U i) :
    Paid F (fun i => ((m i,r₀ i),((Z₀ i,X₀ i),o i),P₀ i,V₀ i))
      (fun i => apply_rows (m i) (Z₀ i) (X₀ i) (o i) (P₀ i) (r₀ i) (V₀ i)) U := by
  have q := Paid.input (F:=F) (a:=fun i => ((m i,r₀ i),((Z₀ i,X₀ i),o i),P₀ i,V₀ i)) (T:=U)
  exact (q.fst.pair ((q.snd.fst.fst.pair q.snd.fst.snd.snd).pair q.snd.snd)).seq
    (paid_migration h g b w t k)

end

end NR53.Repair.Actual.Middle
