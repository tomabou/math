import Rank2.Internal.Window
import Rank2.Internal.Normalize

/-! Read-only view of a compressed instance, its alphabet and its
spanning tree. The table of row addresses and the bordered surface
are built once per instance. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal

open Forest (Tree)
open Surface Frag

abbrev Prepared (d m : ℕ) := Both (Input d m) (Both (Face m) (Layout m))
abbrev Viewed (d m : ℕ) := Code (Prepared d m) (Both Flag (Point m))

namespace Prepared
variable {d m h c : ℕ} {K : Type} [Field K] [DecidableEq K]
    {a : Left m K} {C : Mid m K} {b : Right m K}
    {g : Gauge K} {z : Fin d → K} {T : Tree (Support.all m)}
    {i j : Fin m}

def packet (z : Fin d → K) (T : Tree (Support.all m)) (a : Left m K) (C : Mid m K)
    (b : Right m K) : Prepared d m K :=
  ((z,T.parent,a,C,b),initial a C b,Surface.vector)

def prep (d m : ℕ) : Code (Input d m) (Both (Face m) (Layout m)) :=
  .pair (.seq (.seq .snd .snd) (Dense.load m)) (Read.layout m)

def prepW (m : ℕ) := Dense.area m 4 + m*8

theorem prep_ok (z : Fin d → K) (T : Tree (Support.all m))
    (ha : Small g h a) (hC : Small g h C) (hb : Small g h b) (h₂ : 2 ≤ h) :
    Cost g (prep d m) (z,T.parent,a,C,b) (initial a C b,vector) (prepW m) h := by
  have hp := Peek.snd (A := Point d) (B := Both (Parents m) (Instance m)) g z (T.parent,a,C,b)
  have hc := hp.right.cost (h := h) ⟨ha,hC,hb⟩
  have he := (hc.seq (Dense.load_ok ha hC hb h₂)).pair
    (Read.layout_cost (A := Input d m) g (z,T.parent,a,C,b) m)
  rw [max_self,Nat.zero_add,Nat.max_zero] at he
  exact he

def parents (d m : ℕ) : Code (Prepared d m) (Parents m) := .seq (.seq .fst .snd) .fst
def symbols (d m : ℕ) : Code (Prepared d m) (Point d) := .seq .fst .fst
def layout (d m : ℕ) : Code (Prepared d m) (Layout m) := .seq .snd .snd
def fetch (d m : ℕ) : Fetch (Prepared d m) m := Read.dense (.seq .snd .fst)

structure Valid (g : Gauge K) (h : ℕ) (z : Fin d → K) (T : Tree (Support.all m))
    (a : Left m K) (C : Mid m K) (b : Right m K) : Prop where
  small : Low g h (Input d m) (z,T.parent,a,C,b)
  inj : Function.Injective z
  wide : 2 ≤ h

namespace Valid
variable (hp : Valid g h z T a C b)


theorem parents_ok (hp : Valid g h z T a C b) :
    Cost g (parents d m) (packet z T a C b) T.parent 0 0 :=
  (Peek.fst (A := Input d m) (B := Both (Face m) (Layout m))
    g (z,T.parent,a,C,b) (initial a C b,vector)).right.left.cost (h := 0) (fun i => hp.small.2.1 i)

theorem symbols_ok (hp : Valid g h z T a C b) :
    Cost g (symbols d m) (packet z T a C b) z 0 h :=
  (Peek.fst (A := Input d m) (B := Both (Face m) (Layout m))
    g (z,T.parent,a,C,b) (initial a C b,vector)).left.cost hp.small.1

theorem layout_ok (hp : Valid g h z T a C b) :
    Cost g (layout d m) (packet z T a C b) vector 0 0 :=
  (Peek.snd (A := Input d m) (B := Both (Face m) (Layout m))
    g (z,T.parent,a,C,b) (initial a C b,vector)).right.cost (fun i _ => hp.small.2.1 i)

theorem fetch_ok (hp : Valid g h z T a C b) :
    ReadsAt g (fetch d m) (packet z T a C b) (initial a C b) 42 h := by
  obtain ⟨ha,hC,hb⟩ := hp.small.2.2
  have hc := Dense.load_ok ha hC hb hp.wide
  exact Read.dense_ok ((Peek.snd (A := Input d m) (B := Both (Face m) (Layout m))
    g (z,T.parent,a,C,b) (initial a C b,vector)).left.cost hc.low)

end Valid

omit [DecidableEq K] in
theorem valid (T : Tree (Support.all m)) (hz : Stage.Alphabet g c z) (ha : Small g h a)
    (hC : Small g h C) (hb : Small g h b) :
    Valid g (h+c+2) z T a C b :=
  ⟨⟨hz.2.mono (by omega),fun _ => trivial,ha.mono (by omega),hC.mono (by omega),hb.mono (by omega)⟩,
    hz.1,by omega⟩

def checkOne (d : ℕ) (p : Fin m × Fin m) : Code (Prepared d m) Flag :=
  .seq (Read.data (fetch d m) (layout d m) ![.addr p.1,.addr p.2]) Tableau.inspect

def checkLevel (d m : ℕ) : Code (Prepared d m) Flag := every (checkOne d)
def checkW := Read.dataW 2 42 + cap Tableau.inspect
def checkH (h : ℕ) := max h (cap Tableau.inspect*(h+1))
def checkLevelW (m : ℕ) := (m*m)*(checkW+2)+1

theorem Valid.checkOne_ok (hp : Valid g h z T a C b) (p : Fin m × Fin m) :
    Tests g (checkOne d p) (packet z T a C b)
      (defect (Rect.normal a C b) p.1 p.2 = 0) checkW (checkH h) := by
  have hs : Addresses g ![.addr p.1,.addr p.2] (packet z T a C b) ![p.1,p.2] := by
    intro r
    fin_cases r
    · exact (Cost.addr g (packet z T a C b) p.1).weaken (by decide) le_rfl
    · exact (Cost.addr g (packet z T a C b) p.2).weaken (by decide) le_rfl
  exact ⟨_,(Read.data_ok hp.fetch_ok hp.layout_ok hs).fixed Tableau.inspect,
    Tableau.inspect_iff (a := a) (C := C) (b := b) ![p.1,p.2]⟩

theorem Valid.checkLevel_ok (hp : Valid g h z T a C b) :
    Tests g (checkLevel d m) (packet z T a C b)
      (Rect.Level (Rect.normal a C b)) (checkLevelW m) (checkH h) := by
  have hf := Tests.every (hp.checkOne_ok)
  rw [Fintype.card_prod,Fintype.card_fin] at hf
  exact hf.iff ⟨fun h i j => h (i,j),fun h p => h _ _⟩

end Prepared
end Rank2.Internal

