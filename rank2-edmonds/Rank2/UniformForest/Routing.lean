import Rank2.UniformForest.QuotaRun

set_option autoImplicit false
namespace Rank2.UniformForest
open UniformDense (Post Same tick pass fill fillW fill_ok)
variable {α β : Type} {n m p q k t w b u : ℕ}


open Forest Online Circuit
namespace Queue
open Forest OnlineLocal

variable {A : Wire} {c : ℕ} {Y : Memory m p} {D : Sheet m}
    {K : Type} [Field K] [DecidableEq K] {h : K → ℕ}

variable {B W E : Support m} {i j : Fin m} {r : Road m}
    {q : Circuit.Reader A (Key m (Channel p) Unit)}
    {u : Code A (Forecast.Rows m)} {z : Sample A m (Fin p)}


open PairScan

variable {T : Forest.Tree B} {L : Lead m (Fin p)} {G : Guide m (Fin p)}
    {f g : Bank A Unit (Line m)} {a : Sample A m (Option (Fin p))}

variable {I J : Type} {iOrder : I → ℕ} {jOrder : J → ℕ}

variable {s : Sight A Y} {l : Layout Y} {o : Ref Y}
    {e : I → Line m} {d : ℕ}

variable {z₁ : Bank A (Line m) I} {a₁ : Bank A (Line m) Unit}
    {P : Shelf A m}

variable {O : Memory m p} {U : Finset Y.nodes}
    {H : Tracks O Y} {book : Archive O} {W₀ : Archive.Advice book H}
    {R : Y.nodes → Shelf A m}

namespace Ports

variable {z₂ : Bank A (Line m) (Line m)}


variable {routes : Routes Y}

abbrev Route (routes : Routes Y) := Σ i, ↥(routes i)

def ends (a : Route routes) : Grid Y := (a.1,a.2.val)

theorem faithful : Function.Injective (ends (routes:=routes)) := by
  rintro ⟨i,⟨j,h⟩⟩ ⟨i',⟨j',h'⟩⟩ e
  have hi : i=i' := congrArg Prod.fst e
  have hj : j=j' := congrArg Prod.snd e
  subst i' j'
  rfl

noncomputable def site (routes : Routes Y) : Route routes ↪ Area m :=
  Function.Embedding.trans (⟨ends,faithful⟩ : Route routes ↪ Grid Y) (slot Y)

variable (l : Layout Y) (q : Quotas Y routes)

@[macro_inline] def allowed (k : Area m) :=
  allTrue (both l k) ((q.rows.get (row k)).get (col k)) true

theorem allow (k : Area m) :
    allowed l q k = true ↔ both l k = true ∧ (q.rows.get (row k)).get (col k) = true := by
  simp [allowed,allTrue]

theorem active (k : Area m) (hk : allowed l q k) :
    both l k := ((allow l q k).mp hk).1

@[macro_inline] def cut (k : Area m) (hk : allowed l q k) : Route routes :=
  let x := left l k (active l q k hk)
  let y := right l k (active l q k hk)
  ⟨x.idx,y.idx,(q.test _ _).mp (by
    rw [Ref.idx,Ref.idx,←x.ok,←y.ok]
    exact ((allow l q k).mp hk).2)⟩

theorem sits (k : Area m) (hk : allowed l q k) : site routes (cut l q k hk) = k :=
  stored l k (active l q k hk)

theorem uses : Jobs.Occupies (site routes) (allowed l q) := by
  intro j
  constructor
  · intro hj
    exact ⟨_,sits l q j hj⟩
  · rintro ⟨⟨a,⟨b,hb⟩⟩,rfl⟩
    change allowed l q (address (atRoot Y a) (atRoot Y b)) = true
    rw [allow,both_iff,row_address,col_address]
    exact ⟨⟨l.here _,l.here _⟩,(q.test a b).mpr hb⟩

end Ports
end Queue
end Rank2.UniformForest
