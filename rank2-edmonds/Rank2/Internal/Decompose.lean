import Rank2.Internal.Review
import Rank2.Internal.Queue

/-! Complete quadratic-time construction of the owner vector from
the adjacency matrix and a boundary test. All choices, masks and
parent lookups on the way to the certificate are costed. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Cut

variable {m w h n : ℕ} {K : Type} [Field K] [DecidableEq K] {g : Gauge K}
    {D : Wire} {x : D K} {A : Type} [Monoid A] {G : Web (Fin m) A}
    {p : Priority G} {zero : Fin m} {σ : Fin m → Fin m} {q : Query D m}

def execute (q : Query D m) (zero : Fin m) : ℕ → Program D m
  | 0 => identity m
  | n+1 => .cond (isEmpty D m) (identity m)
      (.keep (examine q zero) (review q (execute q zero n)))

theorem Valid.execute (hq : Valid g q x G w h) (hs : Ordered p σ)
    (hz : zero.val = 0) (n : ℕ) : Solves g (execute q zero n) x p σ w h n := by
  induction n with
  | zero =>
    intro o P X hn ho hr hx
    have he := (Set.ncard_eq_zero ..).mp (Nat.eq_zero_of_le_zero hn)
    subst P
    rw [Cut.execute,Set.ncard_empty]
    have hh := Bill.empty m w X.ncard
    unfold overhead at hh
    rw [Nat.mul_add] at hh
    exact ⟨id,Works.empty ..,(identity_ok g (D := Request D m)
      (request x p σ o ∅ X) m).weaken (by omega) (Nat.zero_le _)⟩
  | succ n ih =>
    intro o P X hn ho hr hx
    have ht := isEmpty_ok g x p σ o P X
    rw [Cut.execute]
    by_cases hp : P = ∅
    · subst P
      have hh := Bill.empty m w X.ncard
      unfold overhead at hh
      rw [Nat.mul_add] at hh
      rw [Set.ncard_empty]
      exact ⟨id,Works.empty ..,(ht.pos rfl (identity_ok g (D := Request D m)
        (request x p σ o ∅ X) m)).weaken (by omega) (Nat.zero_le _)⟩
    obtain ⟨i,z,b,u,Y,W,hb,hy,hc,hw⟩ :=
      hq.examine hs zero hz o P X (Set.nonempty_iff_ne_empty.mpr hp) hr
    obtain ⟨f,a,hf,ha,hs'⟩ := hq.review hs ih ho hn hb hx hy hw
    exact ⟨f,hf,(ht.neg hp (hc.keep ha)).weaken (by omega) (by omega)⟩

def emit (D : Wire) (S : Set (Fin m)) : Code D (Mask m) :=
  .tab (fun i => .flag (included S i))

theorem emit_ok (g : Gauge K) (x : D K) (S : Set (Fin m)) :
    Cost g (emit D S) x (included S) (m*3) 0 :=
  tab_mask (w := 1) (fun i => Tests.make (Cost.flag g x (included S i)) (mem_included ..))

abbrev Out (m : ℕ) := Both (Both (Track m) (Track m)) (Track m)
abbrev Intake (D : Wire) (m : ℕ) := Both D (Edges m)

def begin (D : Wire) (zero : Fin m) : Code (World D m) (Request D m) :=
  .pair .arg (.pair (.addr zero) (.pair (emit _ ({zero}ᶜ)) (emit _ {zero})))

theorem Valid.begin (hq : Valid g q x G w h) (p : Priority G) (σ : Fin m → Fin m)
    (ho : p.root = zero) :
    Cost g (begin D zero) (Cut.world x p σ)
      (request x p σ p.root (body p) {p.root}) (1+6*m) h := by
  subst zero
  have hl := hq.world p σ
  have hi := Cost.addr g (A := World D m) (Cut.world x p σ) p.root
  have ha := emit_ok g (D := World D m) (Cut.world x p σ) (body p)
  have hb := emit_ok g (D := World D m) (Cut.world x p σ) {p.root}
  exact ((Cost.arg hl).pair (hi.pair (ha.pair hb))).weaken (by omega) (by omega)

def owned (q : Query D m) (zero : Fin m) : Code (World D m) (Track m) :=
  .seq (begin D zero) (execute q zero m)

theorem Valid.owned (hq : Valid g q x G w h) (hs : Ordered p σ)
    (ho : p.root = zero) (hz : zero.val = 0) :
    ∃ f, Works p p.root (body p) f ∧
      Cost g (owned q zero) (Cut.world x p σ) f (1+6*m+(m+1)^2*(11*w+958)) h := by
  have hx : Pending G (body p) {p.root} := by
    have hs := Pending.start G (body p)
    simpa only [body,compl_compl] using hs
  obtain ⟨f,hf,hc⟩ := hq.execute hs hz m p.root (body p) _ (slots_le _)
    (fun h => h rfl) (fun h => h rfl) hx
  have hw := Bill.total (w := w) (slots_le (body p)) (slots_le {p.root})
  exact ⟨f,hf,((hq.begin p σ ho).seq hc).weaken (by omega) (by omega)⟩

def decompose (q : Query D m) (zero : Fin m) : Code (Intake D m) (Out m) :=
  .keep (.seq .snd (Queue.order zero))
    (.pair .snd (.seq (.pair (.seq .fst .fst) (.pair (.seq .fst .snd) .snd)) (owned q zero)))

def work (m w : ℕ) := Queue.traceW m m + (1+6*m+(m+1)^2*(11*w+958))

theorem Valid.decompose (hq : Valid g q x G w h) (hl : Linked G Set.univ)
    (hz : zero.val = 0) :
    ∃ (p : Priority G), ∃ σ f, p.root = zero ∧ Ordered p σ ∧ Works p p.root (body p) f ∧
      Cost g (decompose q zero) (x,adj G) ((σ,p.parent),f) (work m w) h := by
  obtain ⟨p,σ,ho,hs,ht⟩ := Queue.order_ok g zero hl
  obtain ⟨f,hf,hc⟩ := hq.owned hs ho hz
  have ha := Cost.snd (A := D) (B := Edges m) x (low_adj g G)
  have hk := Peek.fst (A := Intake D m) (B := Both (Track m) (Track m)) g
    (x,adj G) (σ,p.parent)
  have hp := Cost.snd (A := Intake D m) (B := Both (Track m) (Track m))
    (x,adj G) ht.low
  have hu := (hk.left.cost hq.low).pair ((hk.right.cost (low_adj g G)).pair hp)
  exact ⟨p,σ,f,ho,hs,hf,((ha.seq ht).keep (hp.pair (hu.seq hc))).weaken
    (by unfold work; omega) (by omega)⟩

end Rank2.Internal.Cut

