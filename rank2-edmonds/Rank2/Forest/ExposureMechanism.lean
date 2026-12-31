import Rank2.Forest.ExposureRecord

/-! One scalar operation in the six-step motion. Its fee depends
only on the block clock, not on the input field or its entries. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Expose.Device
open Internal Internal.Cut Play
open Pencil Transfer
open scoped Classical

variable {m d k i j n w h c b' U : ℕ} {K : Type} [Field K] [DecidableEq K]
  {a : Left m K} {C R : Mid m K} {b : Right m K} {x y r t : Fin m}
  {g : Gauge K} {z : Fin d → K} {u : Fin m → K} {D : Book m k K}
  {G : Roads m} {S : Schedule m} {σ : Fin 6 → Fin m} {M : Surface m K}
open Polynomial
variable {J : Finset (Fin 6)} {l : Fin 6} {s : K} {P : ℕ[X]}

structure Gear (d m k : ℕ) where
  reserve : 6 ≤ d
  wide : Enough d
  positive : 0 < k
  N : ℕ
  ambient : m*2+1 ≤ N
  batch : k*2 ≤ N
  pick : Picker d m
  w : ℕ
  P : ℕ[X]
  ok : Fast.Avoids pick w P
  mult : Book.Rebuild m k
  r : ℕ
  H : ℕ
  fast : MM.Valid mult r H

def stepW (m k w : ℕ) := chooseW m k w + recordW m k
def stepH (P : ℕ[X]) (m k N H h : ℕ) := max (max (chooseH P m k h) (recordH k h))
  (Book.denseH N H h)

namespace Gear
variable (f : Gear d m k)

def heat (j : ℕ) := stepH f.P m k f.N f.H (Book.factorH j)

def fresh (i : ℕ) :=  if k ∣ i+1 then Book.rebuildW m k f.r else 0

def elapsed (i : ℕ) := i*stepW m k f.w + i/k*Book.rebuildW m k f.r

theorem elapsed_mono (h : i ≤ n) : f.elapsed i ≤ f.elapsed n :=
  Nat.add_le_add (Nat.mul_le_mul_right _ h) (Nat.mul_le_mul_right _ (Nat.div_le_div_right h))

theorem elapsed_succ (i : ℕ) :
    f.elapsed (i+1) = f.elapsed i + (stepW m k f.w + f.fresh i) := by
  by_cases e : k ∣ i+1
  · rw [elapsed,elapsed,Nat.succ_div,ite_eq_left e,Nat.succ_mul,Nat.succ_mul,
      fresh,ite_eq_left e]
    omega
  rw [elapsed,elapsed,Nat.succ_div,ite_eq_right e,Nat.succ_mul,Nat.add_zero,
    fresh,ite_eq_right e]
  omega

def cursor (i : ℕ) : Fin k := ⟨i%k,Nat.mod_lt i f.positive⟩

def shift (G : Roads m) (S : Schedule m) (hs : S.card ≤ 16*m)
    (σ : Fin 6 → Fin m) (J : Finset (Fin 6)) (l : Fin 6) (i : ℕ) :
    Code (Desk d m k) (Desk d m k) :=
  (chooseF f.pick G S hs σ J l k f.wide).keep (recordF d (f.cursor i) (σ l))

def step (G : Roads m) (S : Schedule m) (hs : S.card ≤ 16*m)
    (σ : Fin 6 → Fin m) (J : Finset (Fin 6)) (l : Fin 6) (i : ℕ) :
    Code (Desk d m k) (Desk d m k) :=
  let p := f.shift G S hs σ J l i
  if k ∣ i+1 then .seq p (resetF d f.mult) else p

theorem shift_ok (hs : S.card ≤ 16*m) (e : State g h j z a C b i u D)
    (hm : Advance G S σ M D.flat (insert l J)) (hl : l ∉ J) (hi : i < 12*m) :
    ∃ u' D', Cost g (f.shift G S hs σ J l i) (entry z u D) (entry z u' D')
      (stepW m k f.w) (f.heat j) ∧ Stored g h j z a C b (i+1) u' D' ∧
      Advance G S σ M D'.flat J ∧ (¬k ∣ i+1 → Free D' (i+1)) := by
  obtain ⟨s,hc,hr,hp⟩ := choose_ok f.ok G hs σ J l f.wide e.data
  have h₁ : height g s ≤ Book.factorH j := by
    obtain ⟨p,hp⟩ := hr; rw [←hp]; exact e.data.symbols.2 p
  have hh := hc.keep (record_ok e.data h₁ (f.cursor i) (σ l))
  have hz := of_regular hp.regular
  have hv := e.free (f.cursor i) le_rfl
  refine ⟨_,_,hh.weaken le_rfl (le_max_left _ _),e.change hi hv hr hz (hm.tiny.zero hz),?_,?_⟩
  · rw [Book.flat_record hv]
    exact hm.step (front_inj e.alphabet.1 f.wide) hl hp
  intro hn p ha
  rw [Bridge.Storage.succ_remainder f.positive hn] at ha
  exact (e.free p (by omega)).record (by
    intro h'
    have hh' : p.val = i%k := congrArg Fin.val h'
    omega)

end Gear
end Rank2.Expose.Device

