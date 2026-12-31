import Rank2.Prime.PairScan

/-! Returning a witness through a displacement adds just one address. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Prime
open Rank2.Internal Transfer Pencil
open scoped PowerSeries

open Rank2.Internal.Cut (AddrV SelectV Track Mask PrimeReply)
open Rank2.Internal.Star (TableW)
open Frag
variable {K : Type} [Field K] [DecidableEq K] {g : Gauge K} {m d h w n l N L : ℕ}
    {A B D : Wire} {x : A K} {y : B K} {W Z : Cells m K}
    {z : Fin d → K} {s : Support m} {o i j k : Fin m}
variable {T : Tariff m} {U V : Prop} {p q : Code A (PrimeReply m)} {r : PrimeReply m K}
variable {E : Supply d m} {need : Bool}
open Atomic
namespace Scan
open Numeric
variable {a b t : K} {u v : Fin m}

def extend (n : ℕ) (k : Fin m) : Code (PrimeReply m) (PrimeReply m) :=
  .pair (.flag true) (.tab fun i => if i.val < n then .atIdx .snd i else .addr k)

def fill (n : ℕ) (k : Fin m) (r : PrimeReply m K) : PrimeReply m K :=
  (true,fun i => if i.val < n then r.2 i else k)

theorem fill_cost (g : Gauge K) (n : ℕ) (k : Fin m) (r : PrimeReply m K) :
    Cost g (extend n k) r (fill n k r) 21 0 := by
  have he : ∀ i : Fin 5, Cost g (if i.val < n then
      (.atIdx .snd i : Code (PrimeReply m) (AddrV m)) else .addr k)
      r ((fill n k r).2 i) 2 0 := by
    intro i
    rw [fill]
    dsimp
    split
    · exact ((Cost.snd (A := Flag) (B := Table (Fin 5) (AddrV m)) r.1
        (y := r.2) (fun _ => trivial)).get i)
    exact (Cost.addr g r k).weaken (by decide) le_rfl
  exact (Cost.flag g r true).pair (Cost.table he)

omit [Field K] [DecidableEq K] in
theorem hit_extend (hh : Hits s (n+1) (fill n k r)) (hn : n < 5) :
    Hits s n r ∧ s k = true := by
  refine ⟨⟨?_,fun h => (by omega)⟩,?_⟩
  · intro i hi
    simpa [fill,hi] using hh.1 i (by omega)
  simpa [fill] using hh.1 ⟨n,hn⟩ (Nat.lt_succ_self n)

omit [DecidableEq K] in
theorem reject_extend (hr : Reject (shift W k t) n r) (hw : Standard W) (hs : Safe W k t)
    (hn : n < 5) : Reject W (n+1) (fill n k r) := by
  refine ⟨rfl,fun s hm hh => ?_⟩
  obtain ⟨ht,hk⟩ := hit_extend hh hn
  exact hr.2 s (transport hw hs hm hk) ht

def fallback (n : ℕ) (k i j : Fin m) : Code (PrimeReply m) (PrimeReply m) :=
  .cond .fst (extend n k) (triple i j k)

theorem fallback_ok (hw : Standard W) (hs : Safe W k t) (hn : n < 5) (hl : 2 ≤ n)
    (hr : Check (shift W k t) n U r)
    (hu : U → ∀ s, Mute W s → s i = true → s j = true → s k = true → False) :
    Executes T g h 2 (fallback n k i j) r (Check W (n+1) V) := by
  have ht : Tests g (.fst : Code (PrimeReply m) _) r (r.1 = true) 0 0 :=
    ⟨r.1,Cost.fst (B := Flag) (D := Table (Fin 5) (AddrV m)) (y := r.1) trivial r.2,Iff.rfl⟩
  apply Executes.cond (n := 1) ht T.positive (Nat.zero_le _)
  · intro he
    have hv := hr.resolve_right (by simp [he])
    exact (Billed.first T (fill_cost g n k r) ((by decide : 21 ≤ allowance).trans T.large)
      (Nat.zero_le _)).gives (.inl (reject_extend hv hw hs hn))
  intro he
  exact three i j k (by omega) (hu (hr.resolve_left (fun hd => he hd.1)).2)

end Scan

end Rank2.Prime
