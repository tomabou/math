import FastLDMI.Tier.Traverse.Mask

/-! # Paid partial or full traversal and batch rewrites at its boundary -/

open Matrix Finset LDMI
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Traverse
open Polar Arbor Unroll Inventory Pulse
noncomputable section
variable {V K : Type} [DecidableEq V] [Fintype V] [Field K]
  {P P₀ : Book V K} {M N A : Polar.Change V K} {Y Z : Bin V K}
  {i j h : V} {l : ℤ} {f : V → K} {B : Bed V K} {c : V → Twig V K}
  {a b p q : ℕ}

variable {x y : State V K} {t : Policy} {z : View V K}
  {r : Axis V} {D : Disk V K} {v : Batch.Frame V K} {s : Entry V K}

variable {u : Store V K}

def seed (r : Axis V) (u : Store V K) (Y : Bin V K) : Pulse (State V K) := do
  let a ← ref u.toBed
  let m ← ref a.m
  let q ← ref a.q
  let c ← ref u.nodes
  let y ← ref Y
  let s ← ref (Stripe.mk m q c)
  let d ← tab r (fun _ => ref (0 : ℤ))
  ref ⟨s,y,d⟩

omit [Fintype V] [DecidableEq V] [Field K] in
theorem seed_val (r : Axis V) (u : Store V K) (Y : Bin V K) :
    (seed r u Y).val = beginFrom u Y := by
  simp only [seed,bind_val,ref_val,tab_val,beginFrom,stripe]

omit [Fintype V] [DecidableEq V] [Field K] in
theorem seed_time (r : Axis V) (u : Store V K) (Y : Bin V K) :
    (seed r u Y).time ≤ 20+r.len*5 := by
  have p := tab_le r (p:=fun _ => ref (0 : ℤ)) (n:=1) (fun _ => le_rfl)
  simp only [seed,bind_time,ref_time]
  omega

variable [DecidableEq K]

def run (r : Axis V) (t : Policy) (u : Store V K) (Y : Bin V K) := do
  let x ← seed r u Y
  let n ← ref r.len
  scan r t n x []

omit [Fintype V] in
theorem run_time (r : Axis V) (t : Policy) (u : Store V K) (Y : Bin V K) :
    (run r t u Y).time ≤ 512*(r.len+1)^2 := by
  have e := seed_time r u Y
  have g := scan_time r t r.len (seed r u Y).val []
  simp only [run,bind_time,ref_time,ref_val]
  nlinarith

theorem run_spec (r : Axis V) (z : t.within 0) (w : Cache P Y All u M)
    (v : Account t.threshold Y All a b) :
    let p := (run r t u Y).val
    ∃ c d, Walk t p.1 c d p.2 (beginFrom u Y) a b := by
  have k := initial z w v
  obtain ⟨y,p,q,es,m,h⟩ := scan_spec r r.len [] k (by rw [r.length_eq]; omega)
  simp only [run,bind_val,ref_val,seed_val,m,List.append_nil]
  exact ⟨p,q,h⟩

theorem run_full (r : Axis V) (m : ℕ) (w : Cache P Y All u M)
    (v : Account m Y All a b) :
    let p := (run r ⟨m,none⟩ u Y).val
    Walk ⟨m,none⟩ p.1 0 0 p.2 (beginFrom u Y) a b ∧
      (∀ i, p.1.bank.owner i = none) ∧ boundary ⟨m,none⟩ p.1 = ∅ := by
  obtain ⟨c,d,h⟩ := run_spec (t:=⟨m,none⟩) r (by intro s e; contradiction) w v
  obtain ⟨f,g⟩ := h.bottom
  obtain ⟨rfl,rfl⟩ := f.full_paid g rfl
  exact ⟨h,f.full_empty g rfl,g.full rfl⟩

def keep (r : Axis V) (t : Policy) (x : State V K) (j : V → V) (H : Matrix V V K) := do
  let z ← makeDeck r x t j H
  Inventory.renew r z

theorem keep_time (r : Axis V) (t : Policy) (x : State V K) (j : V → V)
    (H : Matrix V V K) :
    (keep r t x j H).time ≤ 2560*(r.len+1)^2 := by
  have u := makeDeck_time r x t j H
  have p := renew_time r (makeDeck r x t j H).val
  rw [keep,bind_time]
  nlinarith

theorem keep_val (r : Axis V) (t : Policy) (x : State V K) (j : V → V)
    (H : Matrix V V K) :
    (keep r t x j H).val = (renew r (arrange t x j H)).val := by
  rw [keep,bind_val,makeDeck_val]

theorem keep_account (r : Axis V) (w : Valid t x a b) (j : V → V) (H : Matrix V V K)
    (u : ∀ h ∈ boundary t x, x.part h (j h)) (n : Fintype.card V ≤ t.threshold^2)
    (s : 0 < t.threshold) :
    ∃ c d, Account t.threshold (keep r t x j H).val.1 All c d ∧
      c ≤ a+2*t.threshold ∧ d ≤ b+(Fintype.card V)^2 := by
  rw [keep_val]
  exact renew_account r (w.ready j H u) w.budget n s

theorem keep_active {j : V → V} {H : Matrix V V K} {P₁ : Book V K}
    {O T : Polar.Change V K} {z : V → ℤ} (r : Axis V) (w : Stop t x)
    (g : h ∈ boundary t x) (v : x.nodes h = .fork l f B c)
    (u : Stored P x.bank (x.part h) h x.q M (x.nodes h))
    (d : Update (x.part h) h (j h) P P₁ x.q z)
    (s : Switch (x.part h) h (j h) M O)
    (p : LegalContact (x.part h) z H)
    (k : ActContact (x.part h) O T H) :
    let y := (keep r t x j H).val
    Stored P₁ y.1 (x.part h) (j h) z T (y.2 (j h)) ∧
      ∀ a, t.limit = some a → Guard y.1 (x.part h) (j h) (y.2 (j h)) (a-x.depth h) := by
  obtain ⟨a,e,m⟩ := w.cross g v
  obtain ⟨a₀,b₀⟩ := Inventory.hold (x:=arrange t x j H) (h:=h) (θ:=a-x.depth h)
    r g v u d s p k (by omega)
  rw [keep_val]
  exact ⟨a₀,fun _ m => Option.some.inj (e.symm.trans m) ▸ b₀⟩

theorem keep_passive {j : V → V} {H : Matrix V V K}
    (r : Axis V) (w : Valid t x a b) (m : x.m i ∉ boundary t x) :
    ∀ k, x.part (x.m i) k → (keep r t x j H).val.1.owner k = none := by
  rw [keep_val]
  exact (passive (x:=arrange t x j H) (h:=x.m i) r m).free.mpr (w.local_empty m)

end
end FastLDMI.Tier.Traverse
