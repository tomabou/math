import FastLDMI.Brook.Series

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Brook
open Arms Polar Gale Coast Arms.TJ Shoal Crag Reef
open Global.Finder
noncomputable section

variable {U V K : Type} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V] [Field K]
    {h q m : V → V} {B : Matrix V V K} {s t H δ : Finset V} {Q : V → ℤ}
    {f g x y : V → K} {A : Site V K} {p u : V} {l : List V}
    {d : Axis V} {n c k j : ℕ} {i i' : Fin n} {P R L : List (Fin n)}
    {F : TF.Book V K n} {o : TJ.Extended.Reply V K}
    {ι : U → V} {π : V → U} {price : U → ℤ} {S : Slots U}
    {k₀ p₀ i₀ : U} {x₀ : U → K}
    {e₀ : Fen.Frame δ ι π} {y₀ : ∀ i, Q (ι i) = price i}
    {b₀ : Colors B univ Q} {a₀ : Mono A.zone Q A.normal}

variable {w : Built h q B A H δ m F o c}


variable {u₀ : Ink U V K}

def ink (ι : U → V) (F : TF.Book V K n) (i : Fin n) : Ink U V K :=
  ⟨none,F.arm i ∘ ι,F.pick i⟩

def ledger (ι : U → V) (δ : Finset V) (m : V → V) (A : Site V K)
    (F : TF.Book V K n) (o : TJ.Extended.Reply V K) : Ledger U V K :=
  ⟨(series n δ m A o).map (ink ι F),[],0⟩

theorem unnamed (v : u₀ ∈ (ledger ι δ m A F o).entries) : u₀.name = none := by
  obtain ⟨i,y,rfl⟩ := List.mem_map.mp v
  rfl

theorem absent (i₀ : U) : ¬occurs (ledger ι δ m A F o).entries i₀ := by
  rintro ⟨u,y,b⟩
  rw [unnamed y] at b
  contradiction

theorem special_eq : special (ledger ι δ m A F o).entries = (ledger ι δ m A F o).entries :=
  List.filter_eq_self.mpr (fun e y => by simp [unnamed y])

include e₀

theorem response (i : Fin n) : act x₀ (ink ι F i) = Fen.fill δ π x₀ ⬝ᵥ F.arm i :=
  Fen.Frame.dot (d:=e₀)

include w
theorem useful : Useful (fun _ => True) act (ledger ι δ m A F o).entries := by
  intro P e R h
  obtain ⟨L,i,T,k,rfl,rfl,rfl⟩ := mapped h
  obtain ⟨x,b,m,v⟩ := w.usable k
  have a (j : Fin n) : act (x ∘ ι) (ink ι F j) = x ⬝ᵥ F.arm j :=
    (response (e₀:=e₀) j).trans (by rw [e₀.extend b])
  exact ⟨_,trivial,(Reef.hush_map a).mpr m,by rw [a];exact v⟩

theorem miss (b : Hush (act x₀) (ledger ι δ m A F o).entries) :
    ¬sees h B A.zone A.normal (Fen.fill δ π x₀) :=
  w.miss (w.zeroes (Fen.clean _ _ _) ((Reef.hush_map (response (e₀:=e₀))).mp b))

theorem best (l : List V) (b : First (act x₀) u₀ (ledger ι δ m A F o).entries) :
    Best H l h B A (Fen.fill δ π x₀) u₀.pick := by
  obtain ⟨i,rfl,P,R,g,y,v⟩ := (Reef.first_map (response (e₀:=e₀))).mp b
  exact w.best _ (w.starts (Fen.clean _ _ _) g y v)


end
end FastLDMI.Brook
