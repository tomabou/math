import Rank2.Prime.Tariff
import Rank2.Prime.Mute

/-! A return branch either certifies a condition or gives a bounded support. Index six denotes the decision-only branch. -/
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

def Hits (s : Support m) (n : ℕ) (r : PrimeReply m K) :=
  (∀ a : Fin 5, a.val < n → s (r.2 a) = true) ∧ (5 < n → s = Support.all m)

def Reject (W : Cells m K) (n : ℕ) (r : PrimeReply m K) :=
  r.1 = true ∧ ∀ s : Support m, Mute W s → Hits s n r → False

def Check (W : Cells m K) (n : ℕ) (P : Prop) (r : PrimeReply m K) :=
  Reject W n r ∨ r.1 = false ∧ P

omit [Field K] [DecidableEq K] in
theorem Hits.mono (ha : Hits s n r) (hl : l ≤ n) : Hits s l r :=
  ⟨fun a h => ha.1 a (h.trans_le hl),fun h => ha.2 (h.trans_le hl)⟩

omit [DecidableEq K] in
theorem Reject.mono (ha : Reject W n r) (hl : n ≤ l) : Reject W l r :=
  ⟨ha.1,fun _ hm h => ha.2 _ hm (h.mono hl)⟩

omit [DecidableEq K] in
theorem Reject.global (ha : Reject W n r) : ¬Mute W (Support.all m) :=
  fun h => ha.2 _ h ⟨fun _ _ => rfl,fun _ => rfl⟩

omit [DecidableEq K] in
theorem Reject.local (ha : Reject W n r) (hn : n ≤ 5) :
    ¬Mute W (Cut.included (Set.range r.2)) := by
  intro h
  apply ha.2 _ h
  refine ⟨fun i _ => ?_,fun h => (hn.not_gt h).elim⟩
  exact (Cut.mem_included _ _).mpr ⟨i,rfl⟩

omit [DecidableEq K] in
theorem Check.no (ha : Check W n U r) (h : ¬U) : Reject W n r :=
  ha.resolve_right (fun hv => h hv.2)

omit [DecidableEq K] in
theorem Check.imp (ha : Check W n U r) (h : U → V) : Check W n V r :=
  ha.imp_right (fun ⟨hh,he⟩ => ⟨hh,h he⟩)

omit [DecidableEq K] in
theorem Check.more (ha : Check W n U r) (h : n ≤ l) : Check W l U r :=
  ha.imp_left (fun hh => hh.mono h)

def chain (p q : Code A (PrimeReply m)) :=
  Code.keep p (.cond (.seq .snd .fst) .snd (.seq .fst q))

theorem then_check (hp : Executes T g h l p x (Check W n U)) (hq : U → Executes T g h L q x (Check W n V)) :
    Executes T g h (l+(1+L)) (chain p q) x (Check W n V) := by
  obtain ⟨a,he,ha⟩ := hp
  have ht := Peek.snd (A := A) (B := PrimeReply m) g x a
  have hd : Cost g (.seq (.snd : Code (Both A (PrimeReply m)) _) .fst) (x,a) a.1 0 0 :=
    ht.left.cost trivial
  have hu : Tests g (.seq (.snd : Code (Both A (PrimeReply m)) _) .fst) (x,a)
      (a.1 = true) 0 0 := ⟨_,hd,Iff.rfl⟩
  let M := T.horizon (l+(1+L)) h
  have h₁ : T.horizon l h ≤ M := T.slope _ (Nat.le_add_right ..)
  have h₂ : T.horizon L h ≤ M := T.slope _ (by omega)
  have hc : Yields g (.cond (.seq .snd .fst) .snd (.seq .fst q) : Code (Both A (PrimeReply m)) _)
      (x,a) (Check W n V) (T.limit (1+L)) M := by
    rw [T.limit_add,T.limit_one]
    apply Yields.weaken (w := 0+(1+T.limit L)) (h := max 0 M) _ (by have := T.positive;omega) (by omega)
    apply Yields.cond hu
    · intro h
      exact ⟨a,(ht.cost he.low).weaken (Nat.zero_le _) h₁,.inl
        (ha.resolve_right (by simp [h]))⟩
    intro h
    have hv := hq (ha.resolve_left (fun e => h e.1)).2
    obtain ⟨u,hv,hh⟩ := hv
    refine ⟨u,⟨?_,hv.low.mono h₂⟩,hh⟩
    exact (Code.seq_meets (Peek.fst (A := A) (B := PrimeReply m) g x a) hv.run).weaken
      (by omega) (max_le (Nat.zero_le _) h₂)
  rw [chain,Executes,T.limit_add]
  exact (Yields.keep he hc).weaken le_rfl (max_le h₁ le_rfl)

def slots (need : Bool) : ℕ := if need then 5 else 6

theorem three_slots (need : Bool) : 3 ≤ slots need := by cases need <;> decide
theorem five_slots (need : Bool) : 5 ≤ slots need := by cases need <;> decide

def post (b : Bool) (f : Fin 5 → Fin m) : Code A (PrimeReply m) :=
  .pair (.flag b) (.tab fun t => .addr (f t))

theorem posted (T : Tariff m) (h : ℕ) (g : Gauge K) (x : A K) (b : Bool) (f : Fin 5 → Fin m) :
    Billed T g h 1 (post b f) x (b,f) := by
  have hv := Cost.table (I := Fin 5) (B := AddrV m) (v := f) (fun t => Cost.addr g x (f t))
  exact Billed.first T ((Cost.flag g x b).pair hv) ((by decide : 1+Fintype.card (Fin 5)*(1+2) ≤ allowance).trans T.large)
    (by simp)

def pass (o : Fin m) : Code A (PrimeReply m) := post false (fun _ => o)
def stop (o : Fin m) : Code A (PrimeReply m) := post true (fun _ => o)
def triple (i j k : Fin m) : Code A (PrimeReply m) := post true ![i,j,k,k,k]
def quadruple (i j k l : Fin m) : Code A (PrimeReply m) := post true ![i,j,k,l,l]

theorem accept (o : Fin m) (hu : U) : Executes T g h 1 (pass o) x (Check W n U) :=
  (posted ..).gives (.inr ⟨rfl,hu⟩)

theorem decline (o : Fin m) (hu : ¬Mute W (Support.all m)) :
    Executes T g h 1 (stop o) x (Check W 6 U) :=
  (posted ..).gives (.inl ⟨rfl,fun _ hm hs => hu (hs.2 (by decide) ▸ hm)⟩)

theorem three (i j k : Fin m) (hn : 3 ≤ n)
    (hu : ∀ s, Mute W s → s i = true → s j = true → s k = true → False) :
    Executes T g h 1 (triple i j k) x (Check W n U) :=
  (posted ..).gives (.inl ⟨rfl,fun _ hm hs =>
    hu _ hm (hs.1 0 (by exact lt_of_lt_of_le (by decide : (0:Fin 5).val < 3) hn))
      (hs.1 1 (lt_of_lt_of_le (by decide : (1:Fin 5).val < 3) hn))
      (hs.1 2 (lt_of_lt_of_le (by decide : (2:Fin 5).val < 3) hn))⟩)

theorem four (i j k l : Fin m) (hn : 4 ≤ n)
    (hu : ∀ s, Mute W s → s i = true → s j = true → s k = true → s l = true → False) :
    Executes T g h 1 (quadruple i j k l) x (Check W n U) :=
  (posted ..).gives (.inl ⟨rfl,fun _ hm hs =>
    hu _ hm (hs.1 0 (lt_of_lt_of_le (by decide : (0:Fin 5).val < 4) hn))
      (hs.1 1 (lt_of_lt_of_le (by decide : (1:Fin 5).val < 4) hn))
      (hs.1 2 (lt_of_lt_of_le (by decide : (2:Fin 5).val < 4) hn))
      (hs.1 3 (lt_of_lt_of_le (by decide : (3:Fin 5).val < 4) hn))⟩)

end Rank2.Prime
