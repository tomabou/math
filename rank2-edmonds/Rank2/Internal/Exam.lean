import Rank2.Internal.Billing
import Rank2.Internal.Shade

/-! Compile a refinement request into a pivot, a yes/no result and
the residual mask. External probes are charged only after packing. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Cut

abbrev Request (D : Wire) (m : ℕ) := Both (World D m) (Both (AddrV m) (Both (Mask m) (Mask m)))
abbrev Report (m : ℕ) := Both (PairV m) (Reply m)
abbrev Branch (D : Wire) (m : ℕ) := Both (Request D m) (Report m)
abbrev Program (D : Wire) (m : ℕ) := Code (Request D m) (Track m)

variable {m w h n : ℕ} {K : Type} [Field K] [DecidableEq K] {g : Gauge K}
    {D : Wire} {x : D K} {A : Type} [Monoid A] {G : Web (Fin m) A}
    {p : Priority G} {i z u o : Fin m} {P X : Set (Fin m)}
    {σ : Fin m → Fin m} {q : Query D m}

def request (x : D K) (p : Priority G) (σ : Fin m → Fin m) (o : Fin m)
    (P X : Set (Fin m)) : Request D m K :=
  (world x p σ,o,included P,included X)

def report (i z : Fin m) (b : Bool) (u : Fin m) (Y : Set (Fin m)) : Report m K :=
  ((i,z),b,u,included Y)

theorem Valid.request_low (hq : Valid g q x G w h) (p : Priority G)
    (σ : Fin m → Fin m) (o : Fin m) (P X : Set (Fin m)) :
    Low g h (Request D m) (request x p σ o P X) :=
  ⟨hq.world p σ,trivial,fun _ => trivial,fun _ => trivial⟩

def Solves (g : Gauge K) (c : Program D m) (x : D K) (p : Priority G)
    (σ : Fin m → Fin m) (w h n : ℕ) :=
  ∀ (o : Fin m) (P X : Set (Fin m)), P.ncard ≤ n → o ∉ P → p.root ∉ P → Pending G P X →
    ∃ f, Works p o P f ∧
      Cost g c (request x p σ o P X) f (bill m w P.ncard X.ncard) h

def isEmpty (D : Wire) (m : ℕ) : Code (Request D m) Flag :=
  let mask : Code (Request D m) (Mask m) := .seq (.seq .snd .snd) .fst
  Frag.every (fun i => Frag.opposite (mask.atIdx i))

theorem isEmpty_ok (g : Gauge K) (x : D K) (p : Priority G) (σ : Fin m → Fin m)
    (o : Fin m) (P X : Set (Fin m)) :
    Tests g (isEmpty D m) (request x p σ o P X) (P = ∅) (m*6+1) 0 := by
  have h := Peek.snd (A := World D m) (B := Both (AddrV m) (Both (Mask m) (Mask m)))
    g (world x p σ) (o,included P,included X)
  have h₁ := h.right.left.cost (low_mask g P)
  have h₂ := Tests.every (fun i => (at_mask h₁ i).opposite)
  rw [Fintype.card_fin] at h₂
  exact h₂.iff ⟨Set.eq_empty_of_forall_notMem,fun he => by simp [he]⟩

abbrev Lab (D : Wire) (m : ℕ) := Both (Request D m) (Packing.Output m)

def examine (q : Query D m) (zero : Fin m) : Code (Request D m) (Report m) :=
  let start : Code (Request D m) (Packing.Source m) :=
    .pair (.seq (.seq (.seq (.seq .arg .fst) .snd) .snd) .fst) (.seq (.seq (.seq .arg .snd) .snd) .fst)
  let ctx : Code (Lab D m) (World D m) := .seq .fst .fst
  let ext : Code (Lab D m) (Mask m) := .seq (.seq (.seq .fst .snd) .snd) .snd
  let i : SelectV (Lab D m) m := .atIdx (.seq .snd .snd) zero
  let z := (((ctx.seq .snd).seq .snd).seq .snd).read i
  let iz := i.pair z
  let arg := ((ctx.seq .fst).pair (iz.pair (.snd : Code (Lab D m) _))).pair ext
  .keep (.seq start (Packing.pack m m le_rfl)) (.pair iz (arg.seq (tryAll q zero)))

theorem Valid.examine (hq : Valid g q x G w h) (hs : Ordered p σ) (zero : Fin m)
    (hz : zero.val = 0) (o : Fin m) (P X : Set (Fin m)) (hn : P.Nonempty)
    (hr : p.root ∉ P) :
    ∃ i z b u Y W, p.Base i z P ∧ ReplyOK (AllFit G i z P) X Y b u ∧
      Cost g (examine q zero) (request x p σ o P X)
        (report i z b u Y) (1+14*m+10+W) h ∧
      W+Y.ncard*(P.ncard*(w+29)) ≤ 2+m*7+(X.ncard+1)*(P.ncard*(w+29)) := by
  have ht := Peek.arg (A := Request D m) g (request x p σ o P X)
  have hstart := (ht.left.right.right.left.cost (low_track g σ)).pair
    (ht.right.right.left.cost (low_mask g P))
  obtain ⟨f,hf,hpack⟩ := Packing.sorted g hs P
  let i := f zero
  let z := p.parent i
  have hbase : p.Base i z P := ⟨hr,hf.first zero hz hn,rfl⟩
  obtain ⟨Y,b,u,W,hy,hc,hw⟩ := hq.tryAll hf.packed hn zero i z X
  have hl := Peek.fst (A := Request D m) (B := Packing.Output m)
    g (request x p σ o P X) (P.ncard,f)
  have hr := Peek.snd (A := Request D m) (B := Packing.Output m)
    g (request x p σ o P X) (P.ncard,f)
  have hi := (hr.right.cost (low_track g f)).get zero
  have hz := (hl.left.right.right.right.cost (low_track g p.parent)).read hi
  have hx := hl.left.left.cost hq.low
  have hv := hl.right.right.right.cost (low_mask g X)
  have hp := hr.cost (h := 0) ⟨trivial,low_track g f⟩
  have ha := (hx.pair ((hi.pair hz).pair hp)).pair hv
  have he := (hstart.seq hpack).keep ((hi.pair hz).pair (ha.seq hc))
  exact ⟨i,z,b,u,Y,W,hbase,hy,he.weaken (by omega) (by omega),hw⟩

end Rank2.Internal.Cut

