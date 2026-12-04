# The plane-section correspondence for a torus of revolution is impossible

## Claim and scope

Let a smooth regular simple closed profile (r(s), z(s)) lie in the open r > 0 half-plane, and rotate it about the z-axis. There is no nonconstant holomorphic branched map from the resulting torus to the unit sphere taking every section by a plane through the x-axis into the section of the sphere by that same plane. The claimed equality of images in MathOverflow 278606 implies this pointwise inclusion. The argument allows any degree, including the degree two Jacobi construction in the question, and covers all such smooth profiles. Here holomorphic refers to the conformal structure of the induced metric and the oriented conformal structure on the sphere. The same obstruction applies in the opposite orientation.

## Geometry and coordinates

Parametrize the meridian periodically by a real variable s. Let v(s) = sqrt(r'(s)² + z'(s)²). It is positive. The revolution parametrization is X(s,β) = (r(s)cosβ, r(s)sinβ, z(s)). Its meridional and azimuthal tangent vectors are orthogonal and have lengths v(s) and r(s). Thus α(s) = ∫₀ˢ v(t)/r(t) dt gives the induced metric r(s)²(dα²+dβ²). If L is the meridional period, α(s+L)=α(s)+K, where K>0 is the integral over a period. The positive integrand gives a smooth increasing coordinate, and the shift identity gives surjectivity onto the real line. Consequently u(α) = z(s(α))/r(s(α)) is smooth and K-periodic.

For sphere coordinates (X,Y,Z), stereographic projection from the negative x-pole gives F = (Y+iZ)/(1+X). The reciprocal chart from the positive x-pole is (Y−iZ)/(1−X). They are the usual oriented stereographic coordinates, with plane sections through the x-axis becoming real lines through the origin. A source point at (α,β) has (y,z) = (r sinβ, r u). Hence the same-plane condition is exactly that F is parallel over the reals to W = sinβ + i u, wherever the chart is defined.

Consider the connected strip 0 < β < π. On this strip the source y is nonzero, so the same-plane condition forces Y=0 to imply Z=0 for its sphere image. A sphere pole cannot be hit on the strip. If it were hit, use the chart from the *opposite* pole, sending the image to 0. The holomorphic map in that chart is locally nonconstant because the map is a nonconstant branched covering. By the open mapping theorem its image contains a neighborhood of 0. Yet it omits every purely imaginary nonzero value because Y=0 entails Z=0. This is a contradiction. Thus F is holomorphic, finite and nonzero throughout the strip.

## Analytic obstruction

Let θ(α,β) = arctan(u(α)/sinβ). Since W has strictly positive real part, θ is a smooth choice of its angle. Locally it differs from an argument of F by an integer multiple of π. A nonzero holomorphic function has a local holomorphic logarithm, so its local argument is harmonic.

Write v = sinβ and Q = u²+v². Differentiation gives θ_α = vu'/Q and θ_β = −u cosβ/Q. Computing the Laplacian and dividing by v>0 gives

    (u''+u)(u²+v²) = 2u(u'²−1+v²).

At every α the two sides are affine in v². Evaluation at two distinct values of v² in the strip yields u'' = u. Alternatively, the formal proof avoids a choice of local logarithm. It differentiates the collinearity relation to obtain the two corresponding components of the holomorphic logarithmic derivative F'/F. The Cauchy–Riemann equations give the same identity at any stationary point of u.

Because u is periodic and the profile is not contained in z=0, u² has a positive global maximum at some α₀. There u(α₀)≠0 and u'(α₀)=0. At β=π/2 the harmonic identity gives u''+u=0. At β=π/4 it then gives 0=−u(α₀), a contradiction. The profile cannot lie in z=0, since a positive periodic radius has a stationary point, and the profile would then fail to be regular there.

For an antiholomorphic candidate, precompose in the conformal parameters with (α,β) ↦ (α,π−β). This preserves sinβ and therefore preserves the plane direction, while converting the restriction to the upper strip to a holomorphic map.

## Relation to the original question

The post fixes the planes through the x-axis and the axis of revolution as the z-axis. It supplies a conformal-torus and holomorphic-elliptic-function construction and asks if a slightly different meridional simple closed curve makes the same-plane statement true. The obstruction applies for any smooth regular disjoint profile in that meridional half-plane, and any nonconstant branched conformal mapping with the proposed same-plane property. It makes no assertion about a family of planes assigned to a different family on the target by a nonlinear change of angle. The older MathOverflow discussion rejects a particular Jacobi construction. Its numerical analysis does not supply this general nonexistence argument.

Sources: [MO 278606](https://mathoverflow.net/questions/278606/will-a-slightly-differently-shaped-torus-make-this-guess-about-plane-sections-of), [earlier discussion and amended construction](https://mathoverflow.net/questions/260202/jacobis-elliptic-functions-and-plane-sections-of-a-torus).
