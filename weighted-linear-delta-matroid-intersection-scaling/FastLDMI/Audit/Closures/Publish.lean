import FastLDMI.Audit.Closures.Directory

/-! Physical directory builder using the size returned by `Seq.pack`.
Only the observation exposes the directory as a mathematical function. -/
namespace FastLDMI.Blocking.Emit.Dir.Traces
open LDMI MM Sparse Sparse.Path
variable {V U E K : Type} [DecidableEq V] [Field K] [DecidableEq K]
    {m d : ℕ} (e : V ≃ Fin d)
variable (K)

def build (m : ℕ) (p : U → Row V E) : List U → Result (Array2 d m U)
  | [] =>
    let b := root (m+1) (none : Option U)
    let a := root d b.value
    ⟨a.value,2+1+b.cost+a.cost⟩
  | i::l =>
    let t := build m p l
    let s := (identify (K:=K)).run (m,p i)
    match s.value with
    | none => ⟨t.value,2+2+1+t.cost+1+2+s.cost+2+1⟩
    | some (c,j) =>
      let z := update e t.value c j i
      ⟨z.value,2+2+1+t.cost+1+2+s.cost+2+3+5+z.cost⟩

theorem build_ok (m : ℕ) (p : U → Row V E) (l : List U) :
    seeSlots e (build K e m p l).value = (fill K e m p l).value ∧
    (build K e m p l).cost = (fill K e m p l).cost := by
  induction l with
  | nil =>
    refine ⟨?_,rfl⟩
    funext z
    simp [seeSlots,fill,build,root,Trie.data_flat]
  | cons i l ih =>
    rw [build,fill]
    cases h : ((identify (K:=K)).run (m,p i)).value with
    | none => exact ⟨ih.1,by simp only [ih.2]⟩
    | some y =>
      obtain ⟨c,j⟩ := y
      simp only [update_value,update_cost,ih.1,ih.2,and_self]

structure Snapshot (d m : ℕ) (V E : Type) where
  reader : Deck.Addr m → Row V E
  mate : Deck.Addr m → Deck.Addr m
  table : Array2 d m (Deck.Addr m)

def publish (Z : List (Slot V E)) : Result (Σ m, Snapshot d m V E) :=
  let a := Seq.pack Z
  let m := a.value.size
  let n := m+m+1
  let r := tabulate (.given n) (rowAt m a.value)
  let v := tabulate (.given n) (swap m)
  let u := Seq.all n
  let w := build K e m r.value u.value
  ⟨⟨m,r.value,v.value,w.value⟩,
    1+a.cost+1+1+1+2+r.cost+1+v.cost+1+u.cost+4+w.cost+3⟩

def model (a : Result (Σ m, Snapshot d m V E)) : Result (Σ m, Image V E m) :=
  let t := a.value.2
  ⟨⟨a.value.1,t.reader,t.mate,seeSlots e t.table⟩,a.cost⟩

theorem publish_ok (Z : List (Slot V E)) :
    model e (publish K e Z) = ⟨⟨Z.length,(image K e Z).value⟩,(image K e Z).cost⟩ := by
  have len : (Seq.pack Z).value.size = Z.length := by
    rw [← Array.length_toList,(Seq.pack_spec Z).1]
  dsimp only [publish]
  rw [len]
  simp only [model,image,(build_ok K e _ _ _).1,(build_ok K e _ _ _).2]

end FastLDMI.Blocking.Emit.Dir.Traces
