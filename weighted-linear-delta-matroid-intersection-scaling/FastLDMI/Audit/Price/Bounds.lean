import FastLDMI.Audit.Price.Digit

/-! # Bounds for every request at its actual source and target -/

namespace FastLDMI.Audit.Price
open Numeric Numeric.Entry Numeric.Dispatch CallTree Global
set_option synthInstance.maxSize 1800
set_option maxRecDepth 3200
set_option maxHeartbeats 450000

variable {K : Type} [Field K] [DecidableEq K] {m i N B W d : ℕ}
    {p : Global.Bank m i K} {v : Global.Vouchers} {k : Global.Prices}
    {l : Dual.Limits} {j : History.Page p} {s : List (History.Page p)}

def Additions (p : Global.Bank m i K) (a : Command (Raw.machine p)) (B : ℕ)
    (u : Fin m → ℕ) (δ : Fin (Numeric.Entry.Code.width m i) → ℤ) : Prop :=
  (∀ e, u e ≤ B) ∧
  δ = (Engine.results a.source u).out.2 ∧
  ∃ c : Command (engine p), History.plain c = a ∧
    ∀ e, let x := ((engine p).snap c.source).dual e
         let y := ((engine p).snap c.target).dual e
         |x| ≤ (B : ℤ) ∧ 0 ≤ δ e ∧ δ e ≤ (B : ℤ) ∧ x + δ e = y ∧ |y| ≤ (B : ℤ)

def Verified (a : Command (Raw.machine p)) (B : ℕ) : Prop :=
  (∀ r, a.request = .prepare r → r ≤ B) ∧
  (∀ P ind u, a.request = .width P ind u →
    (∀ i, ((Raw.machine p).views.answer a.result) i ≤ B) ∧ ∀ i, Cap B (u i)) ∧
  ∀ P ind u δ, a.request = .raise P ind u δ → Additions p a B u δ

theorem verify {a : Command (engine p)}
    (s : History.Small l B) (n : p.n + 1 ≤ B) (e : Legal l a) :
    Verified (p:=p) (History.plain a) B := by
  unfold Legal at e
  refine ⟨?_,?_,?_⟩
  · intro r h
    change a.request = _ at h
    rw [h] at e
    exact Nat.le_trans e n
  · intro P ind u h
    change a.request = _ at h
    rw [h] at e
    refine ⟨fun i => Int.ofNat_le.mp ((e.1 i).trans s.shift),?_⟩
    exact fun i v g => (e.2 i v g).trans (max_le s.length n)
  intro P ind u δ h
  change a.request = _ at h
  rw [h] at e
  obtain ⟨rfl,g⟩ := e
  refine ⟨fun i => Int.ofNat_le.mp ((g.width i).trans s.shift),rfl,a,rfl,?_⟩
  intro i
  obtain ⟨r,z,b,e,f⟩ := g.operands i
  exact ⟨r.trans s.price,z,b.trans s.shift,e,(g.after.safe.cells i).trans s.price⟩

theorem large (d W D : ℕ) : d+1 ≤ History.diameter d W D := by
  have a := History.small d W (History.count d W) 0 D
  unfold History.diameter
  apply Nat.le_trans _ (Nat.le_mul_of_pos_right _ (by omega))
  unfold History.coefficient
  omega

theorem reply (w : Covered p v k) (e : History.Checked p W s)
    (size : p.n ≤ d) (b : j ∈ s) :
    ∀ a ∈ History.itinerary j, Verified (p:=p) a (History.diameter d W (History.displacement s)) := by
  obtain ⟨_,_,_,u⟩ := e.uniform w.pos size b
  intro a ha
  obtain ⟨c,f,rfl⟩ := List.mem_map.mp ha
  exact verify u ((Nat.succ_le_succ size).trans (large ..)) (page w j c f)

end FastLDMI.Audit.Price
