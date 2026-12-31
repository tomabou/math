import Rank2.Internal.Clue

/-! Compiling an alignment step with an early exit. The dense
extraction charge is paid only once along the executed branch. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Bridge.Storage
open Surface Transfer Pencil Polynomial
open Forest (Tree)

variable {m d k : ℕ} {K : Type} [Field K] [DecidableEq K]
    {g : Gauge K} {h c j N w H l L e G : ℕ} {z : Fin d → K}
    {a : Left m K} {B S W : Mid m K} {b : Right m K}
    {T : Tree (Support.all m)} {Y : Twin m k K} {r : Fin m} {t : K}
    {F : Book.Rebuild m k} {i : Fin k} {P : ℕ[X]}

abbrev Avoid (d m : ℕ) := Fast.Avoid d (View.count m) 6
abbrev Continue (d m k : ℕ) := Code (Storage d m k) (Clue d m)

def choose (q : Avoid d m) (r : Fin m) : Code (Storage d m k) Scalar :=
  (view .arg).select q (.seq (.seq .arg .fst) .fst) r

def inspect (r : Fin m) : Code (Trial d m k) (View.Found m) :=
  (view .fst).scan r .snd

def branch (F : Book.Rebuild m k) (i : Fin k) (r : Fin m) (Q : Continue d m k) :
    Code (Marked d m k) (Clue d m) :=
  .cond (.seq .snd .fst) (report F r) (.seq .fst (.seq (push i r) Q))

def turn (F : Book.Rebuild m k) (q : Avoid d m) (i : Fin k)
    (r : Fin m) (Q : Continue d m k) : Continue d m k :=
  .keep (choose q r) (.keep (inspect r) (branch F i r Q))

def trialW (m k l : ℕ) :=
  View.formulaW m (Book.readW k) + l + View.scanW m (Book.readW k)

def trialH (P : ℕ[X]) (m k c j : ℕ) :=
  max (View.selectH P m c (readH k j)) (View.scanH (readH k j))

def turnW (m k l : ℕ) := trialW m k l + (1+pushW m k)

def turnH (P : ℕ[X]) (m k c j N H : ℕ) :=
  max (trialH P m k c j) (max (pushH k j) (refreshH N H j))

variable {q : Avoid d m} {Q : Continue d m k}
    (hy : Y.Holds g c h j T a B b S W)
    (hz : Stage.Alphabet g c z)
    (hf : MM.Valid F w H) (hi : m*2+1 ≤ N) (hk : k*2 ≤ N)
    (hq : Fast.Avoids q l P)

include hy hz hq in
theorem choose_ok (r : Fin m) :
    ∃ t, Cost g (choose (k := k) q r) (Y.pack z T.parent) t
      (View.formulaW m (Book.readW k)+l) (View.selectH P m c (readH k j)) ∧
      height g t ≤ c ∧ Protected T.parent r Y.D.flat Y.E.flat Y.u Y.v t := by
  have hp := Peek.arg (A := Storage d m k) g (Y.pack z T.parent)
  obtain ⟨t,ht,⟨u,rfl⟩,he⟩ :=
    (ready hy hp).select (hp.left.left.cost (h := c) hz.2) hz hq r
  exact ⟨_,ht,hz.2 u,he⟩

include hy in
theorem inspect_ok (ht : height g t ≤ c) (r : Fin m) :
    ∃ (f : Bool) (u : Fin m), Cost g (inspect r) (Y.pack z T.parent,t) (f,u)
      (View.scanW m (Book.readW k)) (View.scanH (readH k j)) ∧
      ((f = true ∧ ¬ EdgePass Y.D.flat T.parent r (t-Y.u r) u) ∨
       (f = false ∧ ∀ j, EdgePass Y.D.flat T.parent r (t-Y.u r) j)) := by
  obtain ⟨e,f,_,q⟩ := hy.sizes
  have hm : Book.factorH j ≤ readH k j := Book.readH_ge _ _
  have hp := Peek.fst (A := Storage d m k) (B := Scalar) g (Y.pack z T.parent) t
  have hv := Peek.snd (A := Storage d m k) (B := Scalar) g (Y.pack z T.parent) t
  exact (ready hy hp).scan (hv.cost (ht.trans (by omega : c ≤ readH k j))) r

include hy hz hf hi hk in
theorem branch_ok (free : Y.Vacant i) (ht : height g t ≤ c)
    (hp : Protected T.parent r Y.D.flat Y.E.flat Y.u Y.v t)
    (f : Bool) (u : Fin m)
    (he : (f = true ∧ ¬ EdgePass Y.D.flat T.parent r (t-Y.u r) u) ∨
       (f = false ∧ ∀ j, EdgePass Y.D.flat T.parent r (t-Y.u r) j))
    (next : ∀ {S' W'}, (Y.push i r t).Holds g c h j T a B b S' W' →
      Reports g c z T B b Q ((Y.push i r t).pack z T.parent) (e+reportW m k w) G) :
    Reports g c z T B b (branch F i r Q) ((Y.pack z T.parent,t),f,u)
      (1+pushW m k+e+reportW m k w) (max (pushH k j) (max (refreshH N H j) G)) := by
  let X : Marked d m k K := ((Y.pack z T.parent,t),f,u)
  let L := max (pushH k j) (max (refreshH N H j) G)
  have hh : Reports g c z T B b
      (if f then report F r else Code.seq .fst ((push i r).seq Q))
      X (pushW m k+e+reportW m k w) L := by
    rcases he with ⟨rfl,hn⟩ | ⟨rfl,ha⟩
    · exact (report_ok hy hz hf hi hk hp u hn).weaken (by omega)
        (le_max_of_le_right (le_max_left _ _))
    · obtain ⟨S',W',hy'⟩ := hy.push free ht hp ha
      obtain ⟨e',f',_,q'⟩ := hy.sizes
      have hm : Book.factorH j ≤ pushH k j := Book.appendH_ge _ _
      have hl : Low g (Book.factorH j) (Storage d m k) (Y.pack z T.parent) :=
        ⟨(config_low hz T.parent).mono (by omega),
          ⟨(coord_low hy).1,hy.lowD⟩,⟨(coord_low hy).2,hy.lowE⟩⟩
      have hx := (Peek.fst (A := Trial d m k) (B := View.Found m) g
        (Y.pack z T.parent,t) (false,u)).cost (h := Book.factorH j)
        ⟨hl,ht.trans (by omega)⟩
      exact (Reports.bind hx (Reports.bind (push_ok hy hz ht i r)
        (next hy'))).weaken (by omega) (by unfold L; omega)
  have hx := (Peek.snd (A := Trial d m k) (B := View.Found m) g X.1 X.2).left.cost
    (h := 0) trivial
  obtain ⟨y,ht',hf'⟩ := hh
  exact ⟨y,(Cost.cond hx ht').weaken (by omega) (by unfold L; omega),hf'⟩

include hy hz hf hi hk hq in
theorem turn_ok (free : Y.Vacant i) (r : Fin m)
    (next : ∀ {t S' W'}, (Y.push i r t).Holds g c h j T a B b S' W' →
      Reports g c z T B b Q ((Y.push i r t).pack z T.parent) (e+reportW m k w) G) :
    Reports g c z T B b (turn F q i r Q) (Y.pack z T.parent)
      (turnW m k l+e+reportW m k w) (max (turnH P m k c j N H) G) := by
  obtain ⟨t,ht,hl,hp⟩ := choose_ok hy hz hq r
  obtain ⟨f,u,hu,he⟩ := inspect_ok (z := z) hy hl r
  obtain ⟨y,hy',hs⟩ := branch_ok hy hz hf hi hk free hl hp f u he next
  exact ⟨y,(ht.keep (hu.keep hy')).weaken (by unfold turnW trialW; omega)
    (by unfold turnH trialH; omega),hs⟩

end Rank2.Internal.Bridge.Storage
