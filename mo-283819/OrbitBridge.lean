import ReversibleRule

namespace Mo283819

open Particle

abbrev Placement := Particle × ℤ

def layout (l : List Placement) (x : ℤ) : Cell :=
  l.foldr (fun (p, y) s => if x = y then insert p s else s) ∅

@[simp] theorem mem_layout {l : List Placement} {x : ℤ} {p : Particle} :
    p ∈ layout l x ↔ (p,x) ∈ l := by
  induction l with
  | nil => simp [layout]
  | cons a l ih =>
    obtain ⟨q,y⟩ := a
    change p ∈ (if x = y then insert q (layout l x) else layout l x) ↔ _
    by_cases h : x = y
    · subst y
      simp [ih]
    · simp [h, ih]

def travel (d : ℤ) (l : List Placement) : List Placement :=
  l.map fun (p,x) => (p, x+d*velocity p)

theorem stream_layout (d : ℤ) (l : List Placement) :
    stream d (layout l) = layout (travel d l) := by
  funext x
  ext p
  simp only [stream, Finset.mem_filter, Finset.mem_univ, true_and, mem_layout,
    travel, List.mem_map]
  constructor
  · intro h
    exact ⟨(p,x-d*velocity p),h,by simp⟩
  · rintro ⟨⟨q,y⟩, h, he⟩
    obtain ⟨rfl, ht⟩ := Prod.mk.inj he
    dsimp at ht
    exact (show y = x-d*velocity q by omega) ▸ h

theorem stream_add (a b : ℤ) (c : Config) :
    stream a (stream b c) = stream (a+b) c := by
  funext x
  ext p
  simp only [stream, Finset.mem_filter, Finset.mem_univ, true_and, Int.add_mul]
  rw [← sub_sub]

/-- Over a flight without a collision, the total translation is exactly the
number of elapsed ticks multiplied by each track's velocity. -/
theorem update_iterate_on_flight (n : ℕ) (c : Config)
    (h : ∀ t < n, collision ∘ stream (t : ℤ) c = stream (t : ℤ) c) :
    update^[n] c = stream (n : ℤ) c := by
  induction n with
  | zero =>
    simp only [Function.iterate_zero, id_eq, Nat.cast_zero]
    funext x
    ext p
    simp [stream]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih (fun t ht => h t (by omega)), update,
      h n (by omega), stream_add]
    simp [Nat.cast_succ, add_comm]

def initial : Config :=
  layout [(anchor,0), (radius,6), (count,3), (down,3), (out,4)]

theorem initial_support :
    {x | initial x ≠ ∅} = ({0,3,4,6} : Set ℤ) := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, initial]
  constructor
  · intro h
    have hn := Finset.nonempty_iff_ne_empty.mpr h
    obtain ⟨p,hp⟩ := hn
    simp only [mem_layout, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hp
    tauto
  · intro h
    rcases h with rfl | rfl | rfl | rfl <;> decide

end Mo283819

#print axioms Mo283819.stream_layout
#print axioms Mo283819.update_iterate_on_flight
#print axioms Mo283819.initial_support
