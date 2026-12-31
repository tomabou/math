import Rank2.Internal.IndexLeaf

/-! Call the compressed solver on precisely k slots, then scatter
its result back to the original table. The alphabet is a shared
read-only handle. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Cut
open Polynomial Bundle Prepared
open Forest (Tree)

variable {K : Type} [Field K] [DecidableEq K] {m d h k w H : ℕ}
    {a : Left m K} {b : Right m K} {C : Mid m K} {T : Tree (Support.all m)}
    {g : Gauge K} {z : Fin d → K} {zero : Fin m}
    {A : Type} [Monoid A] {G : Web (Fin m) A} {p : Priority G}
    {σ f l u : Fin m → Fin m} {t : Prepared d m K} {P : ℕ[X]}
    {q : Atom d k} {need : Bool} {L : Set (Fin m)}

abbrev Returned (d m k : ℕ) := Both (Indexed d m) (Prediction k)

def positions (d : ℕ) (hk : k ≤ m) (i : Fin k) : SelectV (Indexed d m) m :=
  .atIdx (.seq .snd .snd) (i.castLE hk)

def returned (d : ℕ) (hk : k ≤ m) (i : Fin k) : SelectV (Returned d m k) m :=
  .atIdx (.seq (.seq .fst .snd) .snd) (i.castLE hk)

def smallInput (d : ℕ) (hk : k ≤ m) : Code (Indexed d m) (Raw d k) :=
  let t : Code (Indexed d m) (Prepared d m) := .seq .fst .fst
  .pair ((t.seq .fst).seq .fst) (Gate.access t (positions d hk))

def subcall (q : Atom d k) (hk : k ≤ m) : Code (Indexed d m) (Prediction m) :=
  .keep (.seq (smallInput d hk) q)
    (.pair (.seq .snd .fst) (Read.scatter (returned d hk) (.seq .snd .snd)))

def subW (m k w : ℕ) := Read.dataW k 42+w+Read.scatterW m k 0
def subH (P : ℕ[X]) (m h d : ℕ) :=
  let b := P.eval (h+d+m)
  max (max h b) (max b (Read.scatterH m b))

theorem smallInput_ok (hp : Prepared.Valid g h z T a C b)
    (p : Priority G) (σ f l u : Fin m → Fin m) (hk : k ≤ m) :
    Cost g (smallInput d hk)
      (source (packet z T a C b) p σ f l,k,u)
      (z,subL (u ∘ Fin.castLE hk) a,subB (u ∘ Fin.castLE hk) C,
        subR (u ∘ Fin.castLE hk) b) (Read.dataW k 42) h := by
  have hl := Peek.fst (A := Source d m) (B := Packing.Output m)
    g (source (packet z T a C b) p σ f l) (k,u)
  have hr := Peek.snd (A := Source d m) (B := Packing.Output m)
    g (source (packet z T a C b) p σ f l) (k,u)
  have ht := hl.left.left.left.cost (h := h) hp.small.1
  have hu := hr.right.cost (low_track g u)
  have hs : Addresses g (positions d hk) (source (packet z T a C b) p σ f l,k,u)
      (u ∘ Fin.castLE hk) := fun i => (hu.get (i.castLE hk)).weaken (by decide) le_rfl
  exact (ht.pair (Gate.access_ok hp hl.left hs)).weaken (by omega) (by omega)

theorem scatter_ok (g : Gauge K) (t : Source d m K) (u : Fin m → Fin m) (hk : k ≤ m)
    (s : Bool) (v : Fin k → K) (hv : Low g H (Prediction k) (s,v)) :
    Cost g (.pair (.seq .snd .fst) (Read.scatter (returned d hk) (.seq .snd .snd)))
      ((t,k,u),s,v) (s,extend (u ∘ Fin.castLE hk) v) (Read.scatterW m k 0)
      (max H (Read.scatterH k H)) := by
  have hl := Peek.fst (A := Indexed d m) (B := Prediction k) g (t,k,u) (s,v)
  have hr := Peek.snd (A := Indexed d m) (B := Prediction k) g (t,k,u) (s,v)
  have hs : Addresses g (returned d hk) ((t,k,u),s,v) (u ∘ Fin.castLE hk) :=
    fun i => ((hl.right.right.cost (low_track g u)).get (i.castLE hk)).weaken (by decide) le_rfl
  have h₁ := hr.left.cost (h := H) hv.1
  have h₂ := hr.right.cost (h := H) hv.2
  exact (h₁.pair (Read.scatter_ok hs h₂)).weaken (by omega) le_rfl

theorem subcall_ok (hq : AtomCorrect need q w P) (hd : 5 < d)
    (hp : Prepared.Valid g h z T a C b) (hk : k ≤ m)
    (hl : Local a C b (Support.all m)) (ha : Active a b (Support.all m))
    (hL : L.Nonempty) (hat : Atomic (system hl ha) L) (hli : Linked (system hl ha) L)
    (hs : Slots L (u ∘ Fin.castLE hk)) (p : Priority G) (σ f l : Fin m → Fin m) :
    Yields g (subcall q hk) (source (packet z T a C b) p σ f l,k,u)
      (fun y => Verdict need a C b (Vacant a C b L) y.1 y.2)
      (subW m k w) (subH P m h d) := by
  let τ := u ∘ Fin.castLE hk
  have hr := sub_system τ hl ha
  have ht := hr.atomic hs.inj hs.covers hat
  have hi := hr.linked hs.inj hs.covers hli
  have hc := smallInput_ok hp p σ f l u hk
  have hn : 0 < k := by
    obtain ⟨i⟩ := hs.nonempty hL
    exact Nat.zero_lt_of_lt i.isLt
  have hh := hq K g h z (subL τ a) (subB τ C) (subR τ b) ⟨hp.inj,hp.small.1⟩
    hp.wide hc.low.2.1 hc.low.2.2.1 hc.low.2.2.2 (sub_local τ hl) (sub_active τ ha) hn ht hi
  have he := eval_mono P (show h+d+k ≤ h+d+m by omega)
  obtain ⟨⟨s,v⟩,hv,hy⟩ := hh.weaken le_rfl he
  have hsc := scatter_ok g (source (packet z T a C b) p σ f l) u hk s v hv.low
  have he' : Read.scatterH k (P.eval (h+d+m)) ≤ Read.scatterH m (P.eval (h+d+m)) :=
    Nat.add_le_add_right (Nat.mul_le_mul_right _ hk) _
  exact ⟨_,((hc.seq hv).keep hsc).weaken le_rfl
    (max_le_max le_rfl (max_le_max le_rfl he')), hs.transfer hL hp.inj hd hy⟩

end Rank2.Internal.Cut

