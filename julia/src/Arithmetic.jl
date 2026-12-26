const Exact = Union{Integer,Rational}
const Enclosure = IA.Interval{BigFloat}
@enum Order Less Equal Greater Unresolved

number(::Type{T},x) where T = T(x)
number(::Type{Enclosure},x::Union{Exact,Irrational}) = IA.interval(BigFloat,x)
number(::Type{Enclosure},x::Enclosure) = x
number(::Type{Enclosure},x) = throw(ArgumentError("rebuild the input from exact data"))
tau(T) = number(T,2)*number(T,π)

struct Indeterminate <: Exception
    reason::String
end
Base.showerror(io::IO, e::Indeterminate) = print(io,e.reason)
usable(x::Enclosure) = IA.isguaranteed(x) && IA.decoration(x)==IA.com &&
                      IA.isbounded(x) && !IA.isempty_interval(x)
usable(x::Real) = isfinite(x)
checked(x) = usable(x) ? x : throw(Indeterminate("invalid or unbounded result"))

function decide(a::Exact,b::Exact)
    isfinite(a) && isfinite(b) || return Unresolved
    a<b ? Less : a>b ? Greater : Equal
end
function decide(a::Enclosure,b::Enclosure)
    usable(a) && usable(b) || return Unresolved
    IA.sup(a)<IA.inf(b) && return Less
    IA.inf(a)>IA.sup(b) && return Greater
    IA.inf(a)==IA.sup(a)==IA.inf(b)==IA.sup(b) ? Equal : Unresolved
end
decide(a::Exact,b::Enclosure) = decide(number(Enclosure,a),b)
decide(a::Enclosure,b::Exact) = decide(a,number(Enclosure,b))
decide(::Real,::Real) = Unresolved

# The internal ordering for a deliberately approximate run is never a certificate.
function order(a,b)
    d = decide(a,b)
    d==Unresolved && throw(Indeterminate("overlapping or invalid bounds"))
    d
end
function order(a::AbstractFloat,b::AbstractFloat)
    checked(a) < checked(b) ? Less : a>b ? Greater : Equal
end
lower(x::Enclosure) = IA.inf(checked(x))
lower(x::Real) = checked(x)

"""Retry a calculation from its original inputs. Use on a single thread."""
function refine(f; bits=96, maxbits=768)
    2<=bits<=maxbits || throw(ArgumentError("invalid precision limits"))
    attempts = NamedTuple[]
    while true
        try
            value = setprecision(f,BigFloat,bits)
            push!(attempts,(;bits,reason=nothing))
            return (;value,attempts)
        catch e
            e isa Indeterminate || rethrow()
            push!(attempts,(;bits,reason=e.reason))
            bits==maxbits && return (;value=nothing,attempts)
            bits = min(2bits,maxbits)
        end
    end
end

"""f() supplies both operands again at each precision, including all constants."""
function certify(f; kwargs...)
    result = refine(;kwargs...) do
        a,b = f()
        order_cert = decide(a,b)
        order_cert==Unresolved && throw(Indeterminate("comparison unresolved"))
        order_cert
    end
    (;decision=something(result.value,Unresolved),result.attempts)
end
