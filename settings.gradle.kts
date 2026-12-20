pluginManagement {
    repositories {
        maven {
            name = "Gradle Plugin Portal"
            url = uri("https://plugins.gradle.org/m2/")
            metadataSources {
                mavenPom()
                artifact()
            }
        }
    }
}

rootProject.name = "ips4o-verify"
