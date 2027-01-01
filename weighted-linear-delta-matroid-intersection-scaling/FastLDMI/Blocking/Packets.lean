import FastLDMI.Blocking.Relay
import FastLDMI.Blocking.Postorder
import FastLDMI.Blocking.Rack

/-!
A stored message contains a positive count, its short direction and
the actual list of real indices giving this direction. Its count and
direction are checked against the same list.
-/

namespace FastLDMI.Blocking.Regions
open LDMI HI Finset Frozen
noncomputable section

variable {T I R K : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R]
  {F : Frozen T I R K} {d : ℕ} {t : Finset T} {s : Finset I}
  {P : Finset (Finset (V T I R))} {C D H : Finset (V T I R)}
  {x y i j : V T I R} {a : R} {b : I}

variable [Field K] [Fintype T] [Fintype I] [Fintype R] {M : Mat (Axes T I) K}
variable {u : Family T I R K}


abbrev Voucher (T I R K : Type) := ℕ × Word (V T I R) K × List I
abbrev Packet (T I R K : Type) := List (Voucher T I R K)
abbrev Stock (T I R K : Type) := R → Packet T I R K

def peak {T I R K : Type} : Packet T I R K → ℕ
  | [] => 0
  | e::L => max e.1 (peak L)

structure Honest (P : Finset (Finset (V T I R))) (u : Family T I R K)
    (x : V T I R) (e : Voucher T I R K) : Prop where
  positive : 0 < e.1
  unique : e.2.2.Nodup
  length : e.2.2.length = e.1
  subset : e.2.2.toFinset ⊆ crew P x
  direction : Ray (Word.decode e.2.1) (u e.2.2.toFinset x)
  nonzero : ∃ i, Word.decode e.2.1 i ≠ 0
  plain : ¬Aux x → Word.Simple e.2.1

structure Offers (d : ℕ) (P : Finset (Finset (V T I R))) (u : Family T I R K)
    (x : V T I R) (L : Packet T I R K) : Prop where
  bound : L.length ≤ (pocket P x).card
  valid : ∀ e ∈ L, Honest P u x e
  detects : 0 < d → ∀ s, 0 < weight P s x → ∀ z, test z (u s x) ≠ 0 →
    ∃ e ∈ L, e.1 = weight P s x ∧ test z (Word.decode e.2.1) ≠ 0

def Ready (F : Frozen T I R K) (d : ℕ) (P : Finset (Finset (V T I R)))
    (u : Family T I R K) (B : Stock T I R K) :=
  ∀ j ∈ F.used, Awake P (tip j) → Offers d P u (tip j) (B j)

variable {L : Packet T I R K} {e : Voucher T I R K} {B : Stock T I R K}

omit [Field K] [Fintype T] [Fintype I] [Fintype R] [DecidableEq T] [DecidableEq I]
    [DecidableEq R] in
theorem le_peak (m : e ∈ L) : e.1 ≤ peak L := by
  induction L with
  | nil => contradiction
  | cons p L ih =>
    rw [peak]
    rcases List.mem_cons.mp m with rfl|k
    · exact le_max_left _ _
    exact (ih k).trans (le_max_right _ _)

omit [Field K] [Fintype T] [Fintype I] [Fintype R] [DecidableEq T] [DecidableEq I]
    [DecidableEq R] in
theorem peak_mem (h : 0 < peak L) : ∃ e ∈ L, e.1 = peak L := by
  induction L with
  | nil => simp [peak] at h
  | cons e L ih =>
    rw [peak] at h ⊢
    rcases le_total e.1 (peak L) with p|p
    · rw [max_eq_right p] at h ⊢
      obtain ⟨i,a,b⟩ := ih h
      exact ⟨_,List.mem_cons_of_mem _ a,b⟩
    exact ⟨_,List.mem_cons_self,(max_eq_left p).symm⟩

omit [Fintype T] [Fintype I] [Fintype R] in
theorem Honest.count (h : Honest P u x e) : e.2.2.toFinset.card = e.1 := by
  rw [List.toFinset_card_of_nodup h.unique,h.length]

omit [Fintype T] [Fintype I] [Fintype R] in
theorem Honest.weight_eq (h : Honest P u x e) : weight P e.2.2.toFinset x = e.1 := by
  rw [weight,inter_eq_left.mpr h.subset,h.count]

theorem Offers.size (h : Offers d P u x L) : peak L ≤ (crew P x).card := by
  by_cases p : 0 < peak L
  · obtain ⟨e,m,g⟩ := peak_mem p
    rw [← g,← (h.valid _ m).count]
    exact card_le_card (h.valid _ m).subset
  omega

theorem Ready.start (F : Frozen T I R K) (d : ℕ) :
    Ready F d ∅ (fun _ => basis) (fun _ => []) := by
  intro j _ _
  refine ⟨by simp,by simp,?_⟩
  intro _ s k
  have c : ClearAt ∅ (tip (T:=T) (I:=I) j) := by simp [ClearAt]
  simp [weight,crew_tip c] at k

def direct (d : ℕ) (i : I) : Packet T I R K :=
  if d = 0 then [] else [(1,Word.single (snd i) 1,[i])]

def packets (d : ℕ) (B : Stock T I R K) : V T I R → Packet T I R K
  | .inr (.inr (.inl i)) => direct d i
  | .inr (.inr (.inr j)) => B j
  | _ => []

theorem Rows.direct (r : Rows M F d P u) (w : Awake P (snd b)) :
    Offers d P u (snd b) (direct d b) := by
  have p : ¬Aux (snd (T:=T) (R:=R) b) := by simp [Aux,snd,tip]
  have b' (s) := r.plain w p s
  have eq : Word.decode (Word.single (snd (T:=T) (R:=R) b) (1:K)) = basis (snd b) := by
    funext i; simp
  by_cases h : d = 0
  · simp only [Regions.direct,h,if_true]
    exact ⟨by simp,by simp,fun a => ((lt_irrefl _) a).elim⟩
  rw [Regions.direct,if_neg h]
  constructor
  · exact pocket_pos .. 
  · intro e m
    obtain rfl := List.mem_singleton.mp m
    refine ⟨Nat.zero_lt_one,by simp,rfl,?_,?_,?_,fun _ => Word.single_simple _ _⟩
    · simp [crew_real w]
    · simp only [eq,b']
      exact Ray.refl _
    exact ⟨snd b,by simp [basis]⟩
  intro _ s k z v
  rw [weight_real w] at k
  have t : b ∈ s := by split at k <;> first | assumption | omega
  refine ⟨_,List.mem_singleton_self _,?_,?_⟩
  · simp [weight_real w,t]
  simp only [eq,← b' s]; exact v

theorem Ready.atBlock (a : Ready F d P u B) (r : Rows M F d P u)
    (m : x ∈ blocks F P H) : Offers d P u x (packets d B x) := by
  rcases (blocks_mem.mp m).2.1.elim with ⟨i,rfl⟩|⟨j,rfl⟩
  · exact r.direct (blocks_real.mp m).2
  obtain ⟨_,l,w⟩ := blocks_tip.mp m
  exact a _ l w

theorem Offers.stay (p : Offers d P u x L) (f : Focus M F d P H) (w : splits H a)
    (m : x ∉ H) : Offers d (insert H P) (renew F d P u H a) x L := by
  have e : x ≠ tip a := (ne_of_mem_of_not_mem w.1 m).symm
  refine ⟨by rw [f.stays m]; exact p.bound,?_,?_⟩
  · intro i q
    obtain ⟨b,n,h,k,m',v,y⟩ := p.valid _ q
    exact ⟨b,n,h,by rw [f.crew_stays m]; exact k,
      by rw [renew,Function.update_of_ne e]; exact m',v,y⟩
  simp only [renew,Function.update_of_ne e,f.weight_old m]
  exact p.detects

theorem Ready.advance (a' : Ready F d P u B) (f : Focus M F d P H)
    (h : ExistsCut F H) (w : splits H a)
    (p : Offers d (insert H P) (renew F d P u H a) (tip a) L) :
    Ready F d (insert H P) (renew F d P u H a) (Function.update B a L) := by
  intro j m k
  by_cases e : j = a
  · subst j; rw [Function.update_self]; exact p
  rw [Function.update_of_ne e]
  exact (a' _ m (awake_insert.mp k).2).stay f w (f.other h w k (by simpa [tip] using e))

end
end FastLDMI.Blocking.Regions
